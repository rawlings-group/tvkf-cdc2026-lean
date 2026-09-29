import ChallengeDeps
import TVKF.Headline

/-!
# Solution: `prop_tvkf` and `prop_tvkf_kl`

The Challenge statements are proved by transporting them to the
formalization (`Estimation.GeneralSystem.prop_tvkf`, `…prop_tvkf_kl`, in
`TVKF.Headline`). The Challenge's definitions are those of the
LeanForControl library, restated over Mathlib alone, with three
differences:

* the stable subspace is the kernel of the stable factor of the
  characteristic polynomial, where the library carries it as the range of a
  chosen real spectral projection; `stableSubspace_eq` identifies the two
  through the Bezout identity of the coprime stable and antistable factors;
* the reachability map sums over `Fin n`, where the library sums over
  `Fin (Fintype.card (Fin n))`; `reachableSubspace_eq` reindexes;
* the covariance recursion is written out, where the library reads it off
  its filter Riccati map; `dre_eq` and `kfErrTrans_eq` are inductions whose
  steps hold by unfolding.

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

lemma dre_eq : ∀ k, S.dre k = S.toGeneral.dre k
  | 0 => rfl
  | k + 1 => by
    change S.dreStep (S.dre k) = S.toGeneral.dreStep (S.toGeneral.dre k)
    rw [dre_eq k]
    rfl

lemma kfErrTrans_eq : ∀ k, S.kfErrTrans k = S.toGeneral.kfErrTrans k
  | 0 => rfl
  | k + 1 => by
    change S.errF (S.dre k) * S.kfErrTrans k =
      S.toGeneral.errF (S.toGeneral.dre k) * S.toGeneral.kfErrTrans k
    rw [kfErrTrans_eq k, S.dre_eq k]
    rfl

lemma isGASkf_iff : S.IsGASkf ↔ S.toGeneral.IsGASkf := by
  simp only [IsGASkf, Estimation.GeneralSystem.IsGASkf, kfErrTrans_eq, norm₂_eq]

lemma isDetectable_iff : S.IsDetectable ↔ S.toGeneral.IsDetectable := Iff.rfl

lemma priorKerDisjointUUC_iff :
    S.PriorKerDisjointUUC ↔ S.toGeneral.PriorKerDisjointUUC := by
  unfold PriorKerDisjointUUC
  rw [unstableUncontrollableSubspace_eq]
  rfl

/-- **`prop:tvkf`**: the time-varying Kalman filter is globally asymptotically
stable if and only if C1 and C2 hold. -/
theorem prop_tvkf : S.IsGASkf ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  rw [isGASkf_iff, isDetectable_iff, priorKerDisjointUUC_iff]
  exact S.toGeneral.prop_tvkf

/-- **`prop:tvkf`, KL form**: there is a nonincreasing `α(k) → 0` with
`‖M(k) a‖₂ ≤ α(k) ‖a‖₂` for all `k` and `a`, if and only if C1 and C2 hold. -/
theorem prop_tvkf_kl :
    (∃ α : ℕ → ℝ, Antitone α ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans k *ᵥ a) ≤ α k * norm₂ a)
      ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  simp only [kfErrTrans_eq, norm₂_eq]
  rw [isDetectable_iff, priorKerDisjointUUC_iff]
  exact S.toGeneral.prop_tvkf_kl

end GeneralSystem

end KalmanStability
