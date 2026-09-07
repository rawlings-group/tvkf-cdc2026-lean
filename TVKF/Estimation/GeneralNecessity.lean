import TVKF.Estimation.StaircaseLQ
import TVKF.LinearSystems.GramianJordan
import TVKF.LinearSystems.IOSS
/-!
# Necessity of C1 and C2 at the general level

The necessity halves of the headline theorem cannot be routed through
the reduction of `Estimation.Reduction`, because the correspondence of
prior penalties itself requires C2. This file replays the two necessity
arguments directly on a `GeneralSystem`: the unobservable-direction
argument for C1, and the patched pinned-kernel argument for C2 (linear
window growth against the sublinear GAS cap). The growth is produced
by the paper's `eq:iosssum` chain — the IOSS Lyapunov summation along
the optimal trajectories, dominated by the optimal cost, against the
antistable gramian — with no penalty correspondence needed.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### C1 is necessary -/

lemma traj_eq_pow_of_zero_inputs (e₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) {T : ℕ} (hu : ∀ k < T, u k = 0) :
    ∀ k ≤ T, S.glq.traj e₀ u k = S.A ^ k *ᵥ e₀ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [LQSystem.traj_zero]
  | succ k ih =>
    intro hk
    rw [LQSystem.traj_succ, ih (by omega), hu k (by omega),
      Matrix.mulVec_zero, add_zero, glq_A_eq, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Along an unobservable real direction, the optimal solution is the
free rollout of the prior mismatch. -/
theorem optTerm_eq_pow_of_unobservable (a : Fin n → ℝ)
    (hCa : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ a) = 0) (T : ℕ) :
    S.optTerm a T = S.A ^ T *ᵥ a := by
  classical
  have hfeas := S.feasible_self a
  have hcost0 : S.gCost a a (fun _ => 0) T = 0 := by
    unfold gCost priorPen
    rw [sub_self]
    have hcost : S.glq.cost a (fun _ => 0) T = 0 := by
      unfold LQSystem.cost
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [S.traj_eq_pow_of_zero_inputs a (fun _ => 0) (fun _ _ => rfl)
        k (Finset.mem_range.mp hk).le]
      rw [S.quadForm_glq_Qs, hCa k]
      simp [quadForm]
    rw [hcost]
    simp [quadForm]
  have hval0 : S.value a T = 0 :=
    le_antisymm
      (le_trans (S.value_le_gCost hfeas _ T) (le_of_eq hcost0))
      (S.value_nonneg a T)
  have hattain : S.priorPen a (S.optInit a T)
      + (1 / 2) * S.glq.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    have h1 := S.gCost_optNoise a T
    unfold gCost at h1
    rw [hval0] at h1
    exact h1
  have hpp := S.priorPen_nonneg a (S.optInit a T)
  have hcost_nn : (0:ℝ)
      ≤ S.glq.cost (S.optInit a T) (S.optNoise a T) T :=
    Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
  have hprior0 : S.priorPen a (S.optInit a T) = 0 := by linarith
  have hcost0' : S.glq.cost (S.optInit a T) (S.optNoise a T) T = 0 := by
    linarith
  have hopt : S.optInit a T = a := by
    obtain ⟨z, hz⟩ := (S.feasible_iff_range a _).mp
      (S.optInit_feasible a T)
    have h1 : quadForm (symmPinv S.hSig0.1) (S.optInit a T - a) = 0 := by
      unfold priorPen at hprior0
      linarith
    rw [hz, quadForm_symmPinv_image S.hSig0] at h1
    have h2 := S.hSig0.mulVec_eq_zero_of_quadForm_eq_zero h1
    rw [← hz] at h2
    have h3 : S.optInit a T = a + 0 := by
      rw [← h2]
      abel
    simpa using h3
  have hctrl0 : ∀ k < T, S.optNoise a T k = 0 := by
    intro k hk
    have hstage : ∀ j ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.glq.Qs (S.glq.traj (S.optInit a T)
            (S.optNoise a T) j)
          + quadForm S.glq.Ru (S.optNoise a T j) :=
      fun j _ => S.glq.stage_nonneg _ _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hstage).mp hcost0' k
      (Finset.mem_range.mpr hk)
    have hQs := S.glq.hQs.quadForm_nonneg (S.glq.traj (S.optInit a T)
      (S.optNoise a T) k)
    have hRu0 : quadForm S.glq.Ru (S.optNoise a T k) = 0 := by
      have hRunn := S.glq.hRu.posSemidef.quadForm_nonneg
        (S.optNoise a T k)
      linarith
    by_contra hne
    exact absurd hRu0 (ne_of_gt (S.glq.hRu.quadForm_pos hne))
  unfold optTerm
  rw [S.traj_eq_pow_of_zero_inputs _ _ hctrl0 T le_rfl, hopt]

/-- **C1 is necessary for GAS** (general coordinates). -/
theorem C1_of_isGAS (hgas : S.IsGAS) : S.C1 := by
  classical
  by_contra hnc1
  -- unfold C1 definitionally (no auto-generated equation lemma, so no
  -- dependency on whichever module first generated it)
  have hnc1' : ¬ ∀ (μ : ℂ) (v : Fin n → ℂ), 1 ≤ ‖μ‖ →
      complexify S.A *ᵥ v = μ • v → complexify S.C *ᵥ v = 0 → v = 0 := hnc1
  push Not at hnc1'
  obtain ⟨μ, v, hμ, hveig, hvC, hvne⟩ := hnc1'
  rw [S.isGAS_iff_sigma, S.isGASsigma_iff_sup] at hgas
  obtain ⟨σ, hσ0, hσb⟩ := hgas
  set vr : Fin n → ℝ := fun i => (v i).re with hvr
  set vi : Fin n → ℝ := fun i => (v i).im with hvi
  have heig : ∀ k, (complexify S.A) ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hveig, smul_smul, ← pow_succ]
  have hre : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).re
      = (S.A ^ k *ᵥ vr) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_re _ v j
  have him : ∀ k j, (((complexify S.A) ^ k *ᵥ v) j).im
      = (S.A ^ k *ᵥ vi) j := by
    intro k j
    rw [← complexify_pow]
    exact complexify_mulVec_im _ v j
  have hkerC : ∀ k, complexify S.C
      *ᵥ ((complexify S.A) ^ k *ᵥ v) = 0 := by
    intro k
    rw [heig k, Matrix.mulVec_smul, hvC, smul_zero]
  have hCr : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vr) = 0 := by
    intro k
    funext i
    have h1 : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).re = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_re] at h1
    have h2 : (fun j => (((complexify S.A) ^ k *ᵥ v) j).re)
        = S.A ^ k *ᵥ vr := funext fun j => hre k j
    rw [h2] at h1
    exact h1
  have hCi : ∀ k, S.C *ᵥ (S.A ^ k *ᵥ vi) = 0 := by
    intro k
    funext i
    have h1 : ((complexify S.C
        *ᵥ ((complexify S.A) ^ k *ᵥ v)) i).im = 0 := by
      rw [hkerC k]
      rfl
    rw [complexify_mulVec_im] at h1
    have h2 : (fun j => (((complexify S.A) ^ k *ᵥ v) j).im)
        = S.A ^ k *ᵥ vi := funext fun j => him k j
    rw [h2] at h1
    exact h1
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (funext hall)
  have hjpos : 0 < ‖v j‖ := norm_pos_iff.mpr hj
  have hgrow : ∀ T, ‖v j‖ ≤ σ T * (‖vr‖ + ‖vi‖) := by
    intro T
    have h1 : ‖μ ^ T • v j‖ = ‖μ‖ ^ T * ‖v j‖ := by
      rw [norm_smul, norm_pow]
    have h2 : ‖v j‖ ≤ ‖μ ^ T • v j‖ := by
      rw [h1]
      have h3 : (1:ℝ) ≤ ‖μ‖ ^ T := one_le_pow₀ hμ
      nlinarith
    have h4 : μ ^ T • v j = ((complexify S.A) ^ T *ᵥ v) j := by
      rw [heig T]
      rfl
    have h5 : ‖μ ^ T • v j‖
        ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := by
      rw [h4]
      have h6 := Complex.norm_le_abs_re_add_abs_im
        (((complexify S.A) ^ T *ᵥ v) j)
      rw [hre T j, him T j] at h6
      exact h6
    have h7 : |(S.A ^ T *ᵥ vr) j| ≤ ‖S.A ^ T *ᵥ vr‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    have h8 : |(S.A ^ T *ᵥ vi) j| ≤ ‖S.A ^ T *ᵥ vi‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ j
    have h9 : ‖S.A ^ T *ᵥ vr‖ ≤ σ T * ‖vr‖ := by
      have h := hσb T vr
      rwa [S.optTerm_eq_pow_of_unobservable vr hCr T] at h
    have h10 : ‖S.A ^ T *ᵥ vi‖ ≤ σ T * ‖vi‖ := by
      have h := hσb T vi
      rwa [S.optTerm_eq_pow_of_unobservable vi hCi T] at h
    calc ‖v j‖ ≤ ‖μ ^ T • v j‖ := h2
    _ ≤ |(S.A ^ T *ᵥ vr) j| + |(S.A ^ T *ᵥ vi) j| := h5
    _ ≤ σ T * ‖vr‖ + σ T * ‖vi‖ := by linarith
    _ = σ T * (‖vr‖ + ‖vi‖) := by ring
  have hlim : Tendsto (fun T => σ T * (‖vr‖ + ‖vi‖)) atTop (nhds 0) := by
    have h := hσ0.mul_const (‖vr‖ + ‖vi‖)
    simpa using h
  have hev := hlim.eventually_lt_const hjpos
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (hgrow T) (not_le.mpr hT)

/-! ### The measured-energy cap (`eq:Venergy`) -/

lemma value_zero (a : Fin n → ℝ) : S.value a 0 = 0 := by
  refine le_antisymm ?_ (S.value_nonneg a 0)
  refine le_trans (S.value_le_gCost (S.feasible_self a)
    (fun _ => 0) 0) ?_
  unfold gCost priorPen
  rw [sub_self, LQSystem.cost_zero]
  simp [quadForm]

/-- One more stage costs at most the measured output energy of the
current terminal error. -/
theorem value_succ_le (a : Fin n → ℝ) (T : ℕ) :
    S.value a (T + 1)
      ≤ S.value a T + (1 / 2) * quadForm S.glq.Qs (S.optTerm a T) := by
  classical
  set e₀ := S.optInit a T with he₀
  set u : ℕ → Fin m → ℝ := S.optNoise a T with hu
  set u' : ℕ → Fin m → ℝ := fun j => if j < T then u j else 0 with hu'
  have h1 := S.value_le_gCost (S.optInit_feasible a T) u' (T + 1)
  rw [← he₀] at h1
  have hc : S.glq.cost e₀ u' (T + 1)
      = S.glq.cost e₀ u' T
        + (quadForm S.glq.Qs (S.glq.traj e₀ u' T)
          + quadForm S.glq.Ru (u' T)) := by
    unfold LQSystem.cost
    rw [Finset.sum_range_succ]
  have hagree : ∀ j < T, u' j = u j := by
    intro j hj
    rw [hu']
    simp [hj]
  have hcostT : S.glq.cost e₀ u' T = S.glq.cost e₀ u T := by
    unfold LQSystem.cost
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [S.glq.traj_congr e₀ fun j hj =>
        hagree j (lt_of_lt_of_le hj (Finset.mem_range.mp hk).le),
      hagree k (Finset.mem_range.mp hk)]
  have huT : u' T = 0 := by
    rw [hu']
    simp
  have hterm : S.glq.traj e₀ u' T = S.optTerm a T := by
    rw [S.glq.traj_congr e₀ fun j hj => hagree j hj]
    rfl
  have h4 : S.priorPen a e₀ + (1 / 2) * S.glq.cost e₀ u T = S.value a T := by
    have h5 := S.gCost_optNoise a T
    unfold gCost at h5
    exact h5
  have h2 : S.gCost a e₀ u' (T + 1)
      = S.value a T + (1 / 2) * quadForm S.glq.Qs (S.optTerm a T) := by
    unfold gCost
    rw [hc, hcostT, huT, hterm]
    have h3 : quadForm S.glq.Ru (0 : Fin m → ℝ) = 0 := by
      simp [quadForm]
    rw [h3]
    linarith
  linarith [h2 ▸ h1]

/-- The value is capped by the cumulative measured energy of the
terminal errors. -/
theorem value_le_sum_optTerm (a : Fin n → ℝ) : ∀ T : ℕ,
    S.value a T
      ≤ ∑ k ∈ Finset.range T, (1 / 2) * quadForm S.glq.Qs (S.optTerm a k)
  | 0 => by
    rw [S.value_zero]
    simp
  | T + 1 => by
    rw [Finset.sum_range_succ]
    have h1 := S.value_succ_le a T
    have h2 := value_le_sum_optTerm a T
    linarith

/-! ### C2 is necessary (patched argument, general coordinates) -/

/-- **The paper's aside** (`paper.tex:538–540`): C1 and ¬C2 force `C ≠ 0`.
Failure of C2 makes the antistable block `A₂` nonempty; `C = 0` would leave
every mode of it unobservable, contradicting C1. -/
theorem C_ne_zero_of_C1_not_C2 (hC1 : S.C1) (hnc2 : ¬ S.C2) : S.C ≠ 0 := by
  classical
  intro hC0
  -- ¬C2 hands over ξ ≠ 0 in ker Σ₀ ∩ uuc, hence a nonempty antistable block
  have hnc2' : ¬ ∀ v : Fin n → ℝ, S.Sig0 *ᵥ v = 0 → v ∈ S.uucSub → v = 0 := hnc2
  push Not at hnc2'
  obtain ⟨ξ, _hξker, hξuuc, hξne⟩ := hnc2'
  have hne2 : Nonempty (Fin S.rk2) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hξstab : ξ ∈ S.stabilizableSub :=
      (S.mem_stabilizableSub_iff_inr ξ).mpr fun i => (hemp.false i).elim
    have h1 := hξuuc ξ hξstab
    exact hξne (dotProduct_self_eq_zero.mp h1)
  haveI := hne2
  haveI : Nontrivial (Matrix (Fin S.rk2) (Fin S.rk2) ℂ) := by
    refine ⟨0, 1, fun h => ?_⟩
    obtain ⟨i⟩ := hne2
    have := congrFun (congrFun h i) i
    simp at this
  -- an eigenvalue of A₂, antistable
  obtain ⟨μ, hμroot⟩ := IsAlgClosed.exists_root
    (complexify S.stairA.toBlocks₂₂).charpoly (by
      rw [Matrix.charpoly_degree_eq_dim]
      exact_mod_cast (Fintype.card_pos (α := Fin S.rk2)).ne')
  have hμspec : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂) :=
    Matrix.mem_spectrum_of_isRoot_charpoly hμroot
  have hμ1 : 1 ≤ ‖μ‖ := S.stairA₂_anti μ hμspec
  -- an eigenvector of A₂ᵀ, lifted by the staircase to an eigenvector of Aᵀ
  have hμT : μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂)ᵀ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose]
    exact hμroot
  have hμT' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.stairA.toBlocks₂₂)ᵀ) := by
    rw [Matrix.spectrum_toLin']
    exact hμT
  obtain ⟨u, hu⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμT').exists_hasEigenvector
  have hAu : (complexify S.stairA.toBlocks₂₂)ᵀ *ᵥ u = μ • u := by
    have h := hu.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  have hune : u ≠ 0 := hu.2
  set z : (Fin S.rk1 ⊕ Fin S.rk2) → ℂ := Sum.elim 0 u with hz
  -- `(stairA)ᵀ (0, u) = μ (0, u)`: the (2,1) block of `stairA` vanishes
  have hSz : (complexify S.stairA)ᵀ *ᵥ z = μ • z := by
    funext i
    cases i with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        smul_zero, complexify_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        S.stairA_inr_inl, Complex.ofReal_zero, zero_mul]
    | inr i =>
      have h := congrFun hAu i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.toBlocks₂₂,
        Matrix.of_apply, complexify_apply, Pi.smul_apply] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hz,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply,
        complexify_apply, mul_zero, Finset.sum_const_zero, zero_add]
      exact h
  set x : Fin n → ℂ := (complexify S.stairW)ᵀ *ᵥ z with hx
  have hAx : (complexify S.A)ᵀ *ᵥ x = μ • x := by
    rw [hx, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← S.stairA_c_comm,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hSz, Matrix.mulVec_smul]
  have hxne : x ≠ 0 := by
    intro h0
    have h1 : complexify S.stairW *ᵥ x = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hx, Matrix.mulVec_mulVec, ← complexify_transpose, ← complexify_mul,
      S.stairW_mul_transpose, complexify_one, Matrix.one_mulVec] at h1
    exact hune (funext fun i => by
      have := congrFun h1 (Sum.inr i)
      simpa [hz] using this)
  -- so μ ∈ spec(Aᵀ) = spec(A): take an eigenvector of A
  have hμA : μ ∈ spectrum ℂ (complexify S.A) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.charpoly_transpose,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact mem_spectrum_of_mulVec_eq_smul hxne hAx
  have hμA' : μ ∈ spectrum ℂ (Matrix.toLin' (complexify S.A)) := by
    rw [Matrix.spectrum_toLin']
    exact hμA
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμA').exists_hasEigenvector
  have hAv : complexify S.A *ᵥ v = μ • v := by
    have h := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at h
  -- `C = 0` makes the mode unobservable; C1 forbids that
  have hCv : complexify S.C *ᵥ v = 0 := by
    rw [hC0, complexify_zero, Matrix.zero_mulVec]
  exact hv.2 (hC1 μ v hμ1 hAv hCv)


set_option maxHeartbeats 1600000 in
-- the spectral constants and the long Cesàro endgame make defeq checks pricier
/-- **C2 is necessary for GAS given C1** (general coordinates). -/
theorem C2_of_isGAS (hC1 : S.C1) (hgas : S.IsGAS) : S.C2 := by
  classical
  by_contra hnc2
  -- **R16, the paper's witness**: ¬C2 hands over ξ ≠ 0 in ker Σ₀ ∩ uuc
  -- directly (`C2` IS the paper's intersection condition)
  obtain ⟨ξ, hξker, hξuuc, hξne⟩ : ∃ ξ : Fin n → ℝ,
      S.Sig0 *ᵥ ξ = 0 ∧ ξ ∈ S.uucSub ∧ ξ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hnc2 fun v hv hvu => hno v hv hvu
  -- its antistable coordinates in the orthonormal staircase frame (B13):
  -- ξ = Wᵀ(0, w), because ξ annihilates the stabilizable subspace, i.e.
  -- its stabilizable block vanishes; orthonormality gives |ξ|² = |w|²
  set w : Fin S.rk2 → ℝ := FIESystem.blk₂ (S.stairWinvᵀ *ᵥ ξ) with hw
  have hξ : ξ = S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.rk1 → ℝ) w := by
    have hinl : ∀ i, (S.stairWinvᵀ *ᵥ ξ) (Sum.inl i) = 0 := by
      intro i
      have hx : S.stairWinv *ᵥ Sum.elim (Pi.single i 1) (0 : Fin S.rk2 → ℝ)
          ∈ S.stabilizableSub := by
        rw [S.mem_stabilizableSub_iff_inr]
        intro j
        rw [Matrix.mulVec_mulVec, S.stairW_mul_stairWinv, Matrix.one_mulVec]
        rfl
      have h1 := hξuuc _ hx
      rw [mulVec_dotProduct_eq] at h1
      simpa [dotProduct, Fintype.sum_sum_type, Pi.single_apply] using h1
    have h2 : S.stairWinvᵀ *ᵥ ξ = Sum.elim (0 : Fin S.rk1 → ℝ) w := by
      funext i
      cases i with
      | inl i => exact hinl i
      | inr i => rfl
    calc ξ = S.stairWᵀ *ᵥ (S.stairWinvᵀ *ᵥ ξ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            S.stairWinv_mul_stairW, Matrix.transpose_one, Matrix.one_mulVec]
      _ = S.stairWᵀ *ᵥ Sum.elim 0 w := by rw [h2]
  have hwne : w ≠ 0 := by
    intro h0
    apply hξne
    rw [hξ, h0]
    simp
  -- the pinned component of every optimizer
  have hpair : ∀ x : Fin n → ℝ,
      w ⬝ᵥ (fun i => (S.stairW *ᵥ x) (Sum.inr i)) = ξ ⬝ᵥ x := by
    intro x
    rw [hξ, mulVec_dotProduct_eq, Matrix.transpose_transpose]
    simp [dotProduct, Fintype.sum_sum_type]
  have hpin : ∀ T, ξ ⬝ᵥ S.optInit ξ T = ξ ⬝ᵥ ξ := by
    intro T
    have h1 : ξ ⬝ᵥ (S.optInit ξ T - ξ) = 0 :=
      S.optInit_feasible ξ T ξ hξker
    rw [dotProduct_sub] at h1
    linarith
  have hξξ : 0 < ξ ⬝ᵥ ξ := by
    obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξne (funext hall)
    have h1 : (0:ℝ) < ξ j * ξ j := mul_self_pos.mpr hj
    have h2 : ∀ i ∈ Finset.univ, (0:ℝ) ≤ ξ i * ξ i :=
      fun i _ => mul_self_nonneg _
    exact Finset.sum_pos' h2 ⟨j, Finset.mem_univ j, h1⟩
  have hww : 0 < w ⬝ᵥ w := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hwne (funext hall)
    have h1 : (0:ℝ) < w j * w j := mul_self_pos.mpr hj
    have h2 : ∀ i ∈ Finset.univ, (0:ℝ) ≤ w i * w i :=
      fun i _ => mul_self_nonneg _
    exact Finset.sum_pos' h2 ⟨j, Finset.mem_univ j, h1⟩
  -- **B13 payoff**: the rows of `W` are orthonormal, so `|ξ|² = |w|²`
  have hξw : ξ ⬝ᵥ ξ = w ⬝ᵥ w := by
    have h := S.transposeW_elim_dot_self w
    rwa [← hξ] at h
  -- **`eq:pin`**: the antistable coordinates of every optimizer satisfy
  -- `|x̂₂(0|T)|₂ ≥ |ξ|₂` — the paper's constant `‖ξ‖²` exactly (B13)
  set c₀ := ξ ⬝ᵥ ξ with hc₀
  have hc₀pos : 0 < c₀ := hξξ
  have hlow : ∀ T, c₀
      ≤ norm₂ (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
    intro T
    set x : Fin S.rk2 → ℝ :=
      FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T) with hx
    have hxW : x = fun i => (S.stairW *ᵥ S.optInit ξ T) (Sum.inr i) := by
      funext i
      rw [hx]
      rfl
    have hwx : w ⬝ᵥ x = ξ ⬝ᵥ ξ := by
      rw [hxW, hpair, hpin]
    have hCS : (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
      simpa [dotProduct, sq] using h1
    rw [hwx, ← hξw] at hCS
    -- Cauchy–Schwarz with `|w| = |ξ|`: `|ξ|² ≤ |x|²`
    have h4 : ξ ⬝ᵥ ξ ≤ x ⬝ᵥ x :=
      le_of_mul_le_mul_left (by rw [← sq]; exact hCS) hξξ
    rw [hc₀, norm₂_sq]
    exact h4
  -- linear growth of the value along full windows
  -- IOSS data along the optimal trajectories (`eq:iosssum` route)
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, hPD, ha₁, ha₂, ha₃, hc₁, hc₂,
    hbounds, hdiss⟩ := exists_ioss_lyapunov_euclid S.A S.C (-S.G) hC1
  -- **the paper's constants**: `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`, `λ̄(Σ₀)`, `λ̄(P)`
  set αQ : ℝ := eigMinPos S.hQi with hαQdef
  have hαQ : 0 < αQ := eigMinPos_pos S.hQi
  have hbQ : ∀ w, αQ * (w ⬝ᵥ w) ≤ quadForm S.Qi w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hQi w
  set αR : ℝ := eigMinPos S.hRi with hαRdef
  have hαR : 0 < αR := eigMinPos_pos S.hRi
  have hbR : ∀ w, αR * (w ⬝ᵥ w) ≤ quadForm S.Ri w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hRi w
  set cr : ℝ := eigMax S.hSig0.1 with hcrdef
  have hcr : 0 ≤ cr := eigMax_nonneg' S.hSig0
  have hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z :=
    fun z => dotProduct_mulVec_le_eigMax_mul_quadForm S.hSig0 z
  set lP : ℝ := eigMax hPD.1 with hlPdef
  have hlP : 0 ≤ lP := eigMax_nonneg' hPD.posSemidef
  have hbP : ∀ x, quadForm P x ≤ lP * (x ⬝ᵥ x) :=
    fun x => quadForm_le_eigMax_dotProduct hPD.1 x
  -- the constants are now opaque to `isDefEq` (their spectral definitions
  -- are recorded in the `set` equations)
  clear_value αQ αR cr lP
  -- `eq:gramian` on the paper's `A₂`, read off the orthonormal staircase (S3.3),
  -- in the paper's Euclidean norm, by the paper's Jordan-form proof (S4.12; on the
  -- assumed Jordan normal form, a named axiom)
  obtain ⟨cB, hcB, hgram⟩ :=
    gramian_growth_jordan_norm₂ S.stairA.toBlocks₂₂ S.stairA₂_anti
  set eT : ℕ → ℕ → Fin n → ℝ := fun T k =>
    S.glq.traj (S.optInit ξ T) (S.optNoise ξ T) k
    with heT
  have hrec : ∀ T k, eT T (k + 1)
      = S.A *ᵥ eT T k + (-S.G) *ᵥ S.optNoise ξ T k := by
    intro T k
    rw [heT]
    simp only
    rw [LQSystem.traj_succ]
    rfl
  -- `eq:iosssum` along the optimum, in the paper's Euclidean norms
  have hsum : ∀ T, a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k)
      ≤ (1 / 2) * quadForm P (eT T 0)
        + c₁ * ∑ k ∈ Finset.range T,
            (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
        + c₂ * ∑ k ∈ Finset.range T,
            ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k)) :=
    fun T => sum_dot_bound_of_ioss (V := fun x => (1 / 2) * quadForm P x)
      (fun x => mul_nonneg (by norm_num) (hPD.posSemidef.quadForm_nonneg x)) hdiss
      (eT T) (S.optNoise ξ T) (hrec T) T
  -- `eq:rhs-bound`: the right side is dominated by the optimal cost, with
  -- the paper's `c_ℓ = max{λ̄(P)λ̄(Σ₀), c₁/λ̲(Q⁻¹), c₂/λ̲(R⁻¹)}` (positive
  -- through its second entry)
  set cV : ℝ := max (lP * cr) (max (c₁ / αQ) (c₂ / αR)) with hcV
  have hcV0 : 0 < cV := by
    have h1 : (0:ℝ) < c₁ / αQ := by positivity
    have h2 := (le_max_left (c₁ / αQ) (c₂ / αR)).trans
      (le_max_right (lP * cr) (max (c₁ / αQ) (c₂ / αR)))
    rw [hcV]
    linarith
  have hrhs : ∀ T, (1 / 2) * quadForm P (eT T 0)
      + c₁ * ∑ k ∈ Finset.range T,
          (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
      + c₂ * ∑ k ∈ Finset.range T, ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
      ≤ lP * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
    intro T
    -- initial-state energy: eq:quadbound on `V_io`, `‖x+y‖² ≤ 2(‖x‖²+‖y‖²)`,
    -- eq:rangebound against the prior term `ℓ_x = ½‖·‖²_{Σ₀†}`
    have h1 : eT T 0 = S.optInit ξ T := rfl
    have h2 : (1 / 2) * quadForm P (eT T 0)
        ≤ 2 * (lP * cr) * S.priorPen ξ (S.optInit ξ T)
          + lP * (ξ ⬝ᵥ ξ) := by
      rw [h1]
      have h3 := hbP (S.optInit ξ T)
      have h4 : S.optInit ξ T ⬝ᵥ S.optInit ξ T
          ≤ 2 * ((S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ)) + 2 * (ξ ⬝ᵥ ξ) := by
        have h5 := dot_add_le_two_mul (S.optInit ξ T - ξ) ξ
        rw [sub_add_cancel] at h5
        exact h5
      have h7 : (S.optInit ξ T - ξ) ⬝ᵥ (S.optInit ξ T - ξ)
          ≤ cr * (2 * S.priorPen ξ (S.optInit ξ T)) := by
        obtain ⟨z, hz⟩ := (S.feasible_iff_range ξ _).mp
          (S.optInit_feasible ξ T)
        unfold priorPen
        rw [hz, quadForm_symmPinv_image S.hSig0]
        linarith [hbr z]
      have h8 := mul_le_mul_of_nonneg_left h4 hlP
      have h9 := mul_le_mul_of_nonneg_left h7 hlP
      nlinarith
    -- stage energies against the stage costs (eq:quadbound, exact)
    have h8 : c₁ * ∑ k ∈ Finset.range T,
        (S.optNoise ξ T k ⬝ᵥ S.optNoise ξ T k)
        ≤ (c₁ / αQ) * ∑ k ∈ Finset.range T,
            quadForm S.Qi (S.optNoise ξ T k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h9 := hbQ (S.optNoise ξ T k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hαQ]
      nlinarith [dot_self_nonneg (S.optNoise ξ T k)]
    have h10 : c₂ * ∑ k ∈ Finset.range T, ((S.C *ᵥ eT T k) ⬝ᵥ (S.C *ᵥ eT T k))
        ≤ (c₂ / αR) * ∑ k ∈ Finset.range T,
            quadForm S.Ri (S.C *ᵥ eT T k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h9 := hbR (S.C *ᵥ eT T k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hαR]
      nlinarith [dot_self_nonneg (S.C *ᵥ eT T k)]
    -- the optimal cost splits into exactly these stage costs
    have h11 : S.priorPen ξ (S.optInit ξ T)
        + (1 / 2) * ∑ k ∈ Finset.range T,
            (quadForm S.Qi (S.optNoise ξ T k)
              + quadForm S.Ri (S.C *ᵥ eT T k))
        = S.value ξ T := by
      have h12 := S.gCost_optNoise ξ T
      unfold gCost at h12
      rw [← h12]
      congr 2
      unfold LQSystem.cost
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [S.quadForm_glq_Qs]
      have h13 : quadForm S.glq.Ru (S.optNoise ξ T k)
          = quadForm S.Qi (S.optNoise ξ T k) := rfl
      rw [h13, heT]
      simp only
      ring
    have h14 : (0:ℝ) ≤ S.priorPen ξ (S.optInit ξ T) :=
      S.priorPen_nonneg _ _
    have h15 : ∀ k ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.Qi (S.optNoise ξ T k) :=
      fun k _ => S.hQi.posSemidef.quadForm_nonneg _
    have h16 : ∀ k ∈ Finset.range T, (0:ℝ)
        ≤ quadForm S.Ri (S.C *ᵥ eT T k) :=
      fun k _ => S.hRi.posSemidef.quadForm_nonneg _
    have h17 : 2 * (lP * cr) * S.priorPen ξ (S.optInit ξ T)
        + (c₁ / αQ) * ∑ k ∈ Finset.range T,
            quadForm S.Qi (S.optNoise ξ T k)
        + (c₂ / αR) * ∑ k ∈ Finset.range T,
            quadForm S.Ri (S.C *ᵥ eT T k)
        ≤ 2 * cV * S.value ξ T := by
      have hm1 : lP * cr ≤ cV := by
        have := le_max_left (lP * cr) (max (c₁ / αQ) (c₂ / αR))
        rw [hcV]
        linarith
      have hm2 : c₁ / αQ ≤ cV := by
        have h18 := le_trans (le_max_left (c₁ / αQ) (c₂ / αR))
          (le_max_right (lP * cr) _)
        rw [hcV]
        linarith
      have hm3 : c₂ / αR ≤ cV := by
        have h18 := le_trans (le_max_right (c₁ / αQ) (c₂ / αR))
          (le_max_right (lP * cr) _)
        rw [hcV]
        linarith
      have hs1 : (0:ℝ) ≤ ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k) :=
        Finset.sum_nonneg h15
      have hs2 : (0:ℝ) ≤ ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k) := Finset.sum_nonneg h16
      have h19 : (lP * cr) * S.priorPen ξ (S.optInit ξ T)
          ≤ cV * S.priorPen ξ (S.optInit ξ T) :=
        mul_le_mul_of_nonneg_right hm1 h14
      have h20 : (c₁ / αQ) * ∑ k ∈ Finset.range T,
          quadForm S.Qi (S.optNoise ξ T k)
          ≤ cV * ∑ k ∈ Finset.range T,
            quadForm S.Qi (S.optNoise ξ T k) :=
        mul_le_mul_of_nonneg_right hm2 hs1
      have h21 : (c₂ / αR) * ∑ k ∈ Finset.range T,
          quadForm S.Ri (S.C *ᵥ eT T k)
          ≤ cV * ∑ k ∈ Finset.range T,
            quadForm S.Ri (S.C *ᵥ eT T k) :=
        mul_le_mul_of_nonneg_right hm3 hs2
      have h22 : 2 * cV * S.priorPen ξ (S.optInit ξ T)
          + cV * (∑ k ∈ Finset.range T,
              quadForm S.Qi (S.optNoise ξ T k))
          + cV * ∑ k ∈ Finset.range T,
              quadForm S.Ri (S.C *ᵥ eT T k)
          = 2 * cV * S.value ξ T := by
        rw [← h11, Finset.sum_add_distrib]
        ring
      linarith
    linarith
  -- `eq:lhs-bound`: the antistable coordinates force linear growth. With
  -- the orthonormal staircase, Parseval gives `|e|₂² ≥ ‖e₂‖∞²` directly
  -- (B13); no intertwiner constant at all.
  have hcoords : ∀ T k, FIESystem.blk₂ (S.stairW *ᵥ eT T k)
      = S.stairA.toBlocks₂₂ ^ k
        *ᵥ FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T) := by
    intro T k
    rw [heT]
    simp only
    exact S.stairW_traj_inr _ _ k
  have hlhs : ∀ T : ℕ, 1 ≤ T →
      cB * T * c₀ ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
    intro T hT
    have h1 := hgram (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) T hT
    have h2 := hlow T
    have h3 : ∀ k, norm₂ (FIESystem.blk₂ (S.stairW *ᵥ eT T k)) ^ 2 ≤ eT T k ⬝ᵥ eT T k := by
      intro k
      rw [norm₂_sq, ← S.stairW_mulVec_dot_self (eT T k)]
      exact S.blk₂_dot_le _
    have h6 : ∑ k ∈ Finset.range T,
        norm₂ (S.stairA.toBlocks₂₂ ^ k
          *ᵥ FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2
        ≤ ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hcoords T k]
      exact h3 k
    have h9 : cB * T * c₀
        ≤ cB * T * norm₂ (FIESystem.blk₂ (S.stairW *ᵥ S.optInit ξ T)) ^ 2 := by
      have h10 : (0:ℝ) ≤ cB * T := by positivity
      exact mul_le_mul_of_nonneg_left h2 h10
    linarith
  -- `eq:Vlinear`: the value grows at least linearly
  set β : ℝ := a₃ * cB * c₀ with hβ
  have hβ0 : 0 < β := by
    rw [hβ]
    positivity
  have hVlin : ∀ T : ℕ, 1 ≤ T →
      β * T ≤ lP * (ξ ⬝ᵥ ξ) + 2 * cV * S.value ξ T := by
    intro T hT
    have h1 := hsum T
    have h2 := hrhs T
    have h3 := hlhs T hT
    have h4 : a₃ * (cB * T * c₀)
        ≤ a₃ * ∑ k ∈ Finset.range T, (eT T k ⬝ᵥ eT T k) :=
      mul_le_mul_of_nonneg_left h3 ha₃.le
    have h5 : β * T = a₃ * (cB * T * c₀) := by
      rw [hβ]
      ring
    rw [h5]
    linarith
  -- `eq:Venergy` cap and the Cesàro contradiction — the paper's `eq:avgerr`
  -- on the Euclidean energies `‖x(k) − x̂(k)‖₂²`, which vanish termwise (GAS)
  obtain ⟨βKL, hβKL⟩ := hgas
  -- the paper's `c_y = ‖C‖²/(2λ̲(R))`, with `R = (R⁻¹)⁻¹` and `‖C‖` the
  -- Euclidean operator norm; positive because C1 ∧ ¬C2 force `C ≠ 0` (the
  -- paper's aside)
  have hC : S.C ≠ 0 := S.C_ne_zero_of_C1_not_C2 hC1 hnc2
  have hp : Nonempty (Fin p) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hC (Matrix.ext fun i _ => (hemp.false i).elim)
  haveI := hp
  set cy : ℝ := opNorm₂ S.C ^ 2 / (2 * eigMin (S.hRi.inv).1) with hcydef
  have hRmin : eigMin (S.hRi.inv).1 = (eigMax S.hRi.1)⁻¹ := eigMin_inv S.hRi
  have hRmax : 0 < eigMax S.hRi.1 := by
    obtain ⟨i⟩ := hp
    exact lt_of_lt_of_le (S.hRi.eigenvalues_pos i) (eigenvalue_le_eigMax S.hRi.1 i)
  have hcy : 0 < cy := by
    rw [hcydef, hRmin]
    exact div_pos (pow_pos (opNorm₂_pos_of_ne_zero hC) 2) (by positivity)
  have hyb : ∀ x, (1 / 2) * quadForm S.glq.Qs x ≤ cy * (x ⬝ᵥ x) := by
    intro x
    rw [S.quadForm_glq_Qs]
    have h1 := quadForm_le_eigMax_dotProduct S.hRi.1 (S.C *ᵥ x)
    have h2 := dotProduct_mulVec_self_le S.C x
    have h4 : cy = (1 / 2) * eigMax S.hRi.1 * opNorm₂ S.C ^ 2 := by
      rw [hcydef, hRmin]
      field_simp
    rw [h4]
    nlinarith [hRmax.le]
  clear_value cy
  set F : ℕ → ℝ := fun k => S.optTerm ξ k ⬝ᵥ S.optTerm ξ k with hF
  have hF0 : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun k => norm₂ (S.optTerm ξ k)) atTop (nhds 0) :=
      squeeze_zero (fun k => norm₂_nonneg _) (fun k => hβKL k ξ)
        (βKL.tendsto_zero' (norm₂ ξ) (norm₂_nonneg _))
    have h2 := h1.pow 2
    simp only [norm₂_sq] at h2
    simpa [hF] using h2
  have hup : ∀ T, S.value ξ T ≤ cy * ∑ k ∈ Finset.range T, F k := by
    intro T
    refine le_trans (S.value_le_sum_optTerm ξ T) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact hyb (S.optTerm ξ k)
  have hces := hF0.cesaro
  set δ : ℝ := β / (2 * cV * cy) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hξξ0 : (0:ℝ) ≤ ξ ⬝ᵥ ξ := dot_self_nonneg ξ
  set cA : ℝ := lP * (ξ ⬝ᵥ ξ) / (2 * cV * cy) with hcA
  have hcA0 : 0 ≤ cA := by
    rw [hcA]
    exact div_nonneg (mul_nonneg hlP hξξ0) (by positivity)
  have hδle : ∀ T : ℕ, 1 ≤ T →
      δ - cA / T ≤ (T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k := by
    intro T hT
    have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
    have h1 := hVlin T hT
    have h2 := hup T
    have hden : (0:ℝ) < 2 * cV * cy := by positivity
    have h3 : β * T ≤ lP * (ξ ⬝ᵥ ξ)
        + 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
      have h4 : 2 * cV * S.value ξ T
          ≤ 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    rw [smul_eq_mul, hδ, hcA, inv_mul_eq_div, le_div_iff₀ hTpos]
    have hexp : (β / (2 * cV * cy) - lP * (ξ ⬝ᵥ ξ) / (2 * cV * cy) / T) * T
        = (β * T - lP * (ξ ⬝ᵥ ξ)) / (2 * cV * cy) := by
      field_simp
    rw [hexp, div_le_iff₀ hden]
    calc β * T - lP * (ξ ⬝ᵥ ξ)
        ≤ 2 * cV * (cy * ∑ k ∈ Finset.range T, F k) := by
          linarith
      _ = (∑ k ∈ Finset.range T, F k) * (2 * cV * cy) := by
          ring
  -- eventual contradiction
  have hev1 := hces.eventually_lt_const (by linarith : (0:ℝ) < δ / 2)
  have hev2 : ∀ᶠ T : ℕ in atTop, cA / T < δ / 2 := by
    have h1 : Tendsto (fun T : ℕ => cA / (T:ℝ)) atTop (nhds 0) := by
      have h2 := tendsto_natCast_atTop_atTop (R := ℝ)
      exact Tendsto.div_atTop tendsto_const_nhds h2
    exact h1.eventually_lt_const (by linarith)
  obtain ⟨T, hT⟩ := ((hev1.and hev2).and (eventually_ge_atTop 1)).exists
  obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hT
  have h1 := hδle T hT3
  have h2 : δ - cA / T > δ / 2 := by linarith
  have h3 : ((T:ℝ)⁻¹ • ∑ k ∈ Finset.range T, F k) < δ / 2 := hT1
  linarith
end GeneralSystem

end Estimation
