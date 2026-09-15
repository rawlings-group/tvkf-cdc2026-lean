import ChallengeDeps
import TVKF.Estimation.Arrival

/-!
# Solution: `prop_tvkf` and `prop_tvkf_kl`

The Challenge statements are proved by transporting them to the library
(`Estimation.GeneralSystem.prop_tvkf`, `…prop_tvkf_kl`). The Challenge's
definitions are the library's, restated over Mathlib alone, with one
difference: the Challenge states the stable subspace as the kernel of the
stable factor of the characteristic polynomial, while the library carries
it as the range of a chosen real spectral projection. `stableSub_eq`
identifies the two through the Bezout identity of the coprime factors.
-/

namespace KalmanStability

open Matrix Polynomial

/-! ### Definitions shared with the library, by unfolding -/

lemma norm₂_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) : norm₂ x = LinearSystems.norm₂ x := rfl

lemma complexify_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℝ) : complexify A = LinearSystems.complexify A := rfl

lemma complexifyVec_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    complexifyVec v = LinearSystems.complexifyVec v := rfl

lemma stabPoly_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    stabPoly M = LinearSystems.stabPoly M := rfl

lemma isDetectable_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) :
    IsDetectable A C ↔ LinearSystems.IsDetectable A C := Iff.rfl

/-! ### The stable subspace: kernel of the stable factor = range of the projection -/

/-- A matrix commuting with `M` commutes with every polynomial in `M`. -/
lemma aeval_mul_comm_of_comm {d : ℕ} {M P : Matrix (Fin d) (Fin d) ℂ}
    (h : M * P = P * M) (q : Polynomial ℂ) : aeval M q * P = P * aeval M q := by
  have hc : Commute M P := h
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, mul_assoc, (hc.pow_left k).eq, ← mul_assoc, Algebra.commutes, mul_assoc]

lemma mem_stableSub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ∈ stableSub A ↔
      aeval (LinearSystems.complexify A) (LinearSystems.stabPoly (LinearSystems.complexify A)) *ᵥ
        LinearSystems.complexifyVec v = 0 := Iff.rfl

/-- The Challenge's stable subspace is the library's: a vector is killed by the
stable factor iff its antistable component vanishes, by the Bezout identity
`u·stab + w·anti = 1` of the coprime factors. -/
lemma stableSub_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    stableSub A = LinearSystems.stableSub A := by
  ext v
  rw [mem_stableSub, LinearSystems.stableSub, LinearMap.mem_range]
  set M := LinearSystems.complexify A with hM
  set Pst := aeval M (LinearSystems.stabPoly M) with hPst
  set Pan := aeval M (LinearSystems.antiPoly M) with hPan
  set Ps := LinearSystems.stabProj A with hPs
  set Pa := LinearSystems.antiProj A with hPa
  have hstabPs : Pst * LinearSystems.complexify Ps = 0 := LinearSystems.stabPoly_mul_stabProj A
  have hantiPa : Pan * LinearSystems.complexify Pa = 0 := LinearSystems.antiPoly_mul_antiProj A
  constructor
  · -- killed by the stable factor ⇒ the antistable component vanishes ⇒ `v = Ps v`
    intro hv
    refine ⟨v, ?_⟩
    -- `Pa v = 0`, read after complexification
    have hMPa : M * LinearSystems.complexify Pa = LinearSystems.complexify Pa * M := by
      rw [hM, ← LinearSystems.complexify_mul, ← LinearSystems.complexify_mul,
        LinearSystems.antiProj_comm]
    obtain ⟨u, w, huw⟩ := LinearSystems.isCoprime_stabPoly_antiPoly M
    have hPav : LinearSystems.complexify Pa *ᵥ LinearSystems.complexifyVec v = 0 := by
      have h1 : (aeval M u * Pst) *ᵥ (LinearSystems.complexify Pa *ᵥ
          LinearSystems.complexifyVec v) = 0 := by
        rw [mulVec_mulVec, mul_assoc, aeval_mul_comm_of_comm hMPa, ← mul_assoc,
          ← mulVec_mulVec, hv, mulVec_zero]
      have h2 : (aeval M w * Pan) *ᵥ (LinearSystems.complexify Pa *ᵥ
          LinearSystems.complexifyVec v) = 0 := by
        rw [mulVec_mulVec, mul_assoc, hantiPa, mul_zero, zero_mulVec]
      calc LinearSystems.complexify Pa *ᵥ LinearSystems.complexifyVec v
          = aeval M (u * LinearSystems.stabPoly M + w * LinearSystems.antiPoly M) *ᵥ
              (LinearSystems.complexify Pa *ᵥ LinearSystems.complexifyVec v) := by
            rw [huw, map_one, one_mulVec]
        _ = 0 := by rw [map_add, map_mul, map_mul, add_mulVec, h1, h2, add_zero]
    have hPav' : Pa *ᵥ v = 0 := by
      rw [← LinearSystems.complexifyVec_eq_zero_iff, ← LinearSystems.complexify_mulVec, hPav]
    have hsum : Ps *ᵥ v + Pa *ᵥ v = v := by
      rw [← add_mulVec, hPs, hPa, LinearSystems.stabProj_add_antiProj, one_mulVec]
    rw [hPav', add_zero] at hsum
    simpa [mulVecLin_apply] using hsum
  · -- in the range of the stable projection ⇒ killed by the stable factor
    rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, ← LinearSystems.complexify_mulVec, mulVec_mulVec, hstabPs, zero_mulVec]

/-! ### The system bridge -/

namespace System

variable {n m p : ℕ} (S : System n m p)

/-- The Challenge's system data as the library's `Estimation.GeneralSystem`. -/
def toGeneral : Estimation.GeneralSystem n m p :=
  ⟨S.A, S.G, S.C, S.Sig0, S.Qi, S.Ri, S.hSig0, S.hQi, S.hRi⟩

lemma dre_eq : ∀ k, S.dre k = S.toGeneral.dre k
  | 0 => rfl
  | k + 1 => by
    change S.dreStep (S.dre k) = S.toGeneral.dreStep (S.toGeneral.dre k)
    rw [dre_eq k]; rfl

lemma kfErrTrans_eq : ∀ k, S.kfErrTrans k = S.toGeneral.kfErrTrans k
  | 0 => rfl
  | k + 1 => by
    change S.errF (S.dre k) * S.kfErrTrans k =
      S.toGeneral.errF (S.toGeneral.dre k) * S.toGeneral.kfErrTrans k
    rw [kfErrTrans_eq k, S.dre_eq k]; rfl

lemma isGASkf_iff : S.IsGASkf ↔ S.toGeneral.IsGASkf := by
  simp only [IsGASkf, Estimation.GeneralSystem.IsGASkf, kfErrTrans_eq, norm₂_eq]

lemma C1_iff : S.C1 ↔ S.toGeneral.C1 := Iff.rfl

lemma reachSub_eq : S.reachSub = S.toGeneral.reachSub := rfl

lemma stabilizableSub_eq : S.stabilizableSub = S.toGeneral.stabilizableSub := by
  rw [stabilizableSub, Estimation.GeneralSystem.stabilizableSub, reachSub_eq, stableSub_eq]
  rfl

lemma uucSub_eq : S.uucSub = S.toGeneral.uucSub := by
  ext v
  change (∀ u ∈ S.stabilizableSub, u ⬝ᵥ v = 0) ↔ ∀ u ∈ S.toGeneral.stabilizableSub, u ⬝ᵥ v = 0
  rw [stabilizableSub_eq]

lemma C2_iff : S.C2 ↔ S.toGeneral.C2 := by
  simp only [C2, Estimation.GeneralSystem.C2, uucSub_eq]
  rfl

/-- **`prop:tvkf`**: the time-varying Kalman filter is globally asymptotically
stable if and only if C1 and C2 hold. -/
theorem prop_tvkf : S.IsGASkf ↔ S.C1 ∧ S.C2 := by
  rw [isGASkf_iff, C1_iff, C2_iff]
  exact S.toGeneral.prop_tvkf

/-- **`prop:tvkf`, KL form**: there is a nonincreasing `α(k) → 0` with
`‖M(k) a‖₂ ≤ α(k) ‖a‖₂` for all `k` and `a`, if and only if C1 and C2 hold. -/
theorem prop_tvkf_kl :
    (∃ α : ℕ → ℝ, Antitone α ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      ∀ (k : ℕ) (a : Fin n → ℝ), norm₂ (S.kfErrTrans k *ᵥ a) ≤ α k * norm₂ a)
      ↔ S.C1 ∧ S.C2 := by
  simp only [kfErrTrans_eq, norm₂_eq]
  rw [C1_iff, C2_iff]
  exact S.toGeneral.prop_tvkf_kl

end System

end KalmanStability
