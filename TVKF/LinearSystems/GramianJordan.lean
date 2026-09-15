import TVKF.LinearSystems.JordanNormalForm
import TVKF.LinearSystems.PolynomialSamplingLagrange
import TVKF.LinearSystems.Complexify
import TVKF.LinearSystems.EuclidNorm
import Architect

/-!
# Gramian growth by the paper's Jordan-form route

Everything below the block section depends on
`LinearSystems.JordanNormalForm.jordan_normal_form`, proved in
`JordanNormalForm.lean` from the Linear Algebra Done Right formalization
(a pinned dependency). The C2-necessity argument of `prop:tvkf` consumes
`gramian_growth_jordan_norm₂` below.
-/

namespace LinearSystems

open Matrix Finset Filter Polynomial
open scoped Matrix.Norms.Operator Topology

/-! ### A single Jordan block in coordinates -/

section Block

variable (lam : ℂ) (m : ℕ)

/-- The nilpotent shift of a Jordan block, acting on coordinates by
`(N c)_r = c_{r+1}` (and `0` on the last coordinate). -/
private def shiftN (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s =>
    if h : r.val + 1 < m then (if s = ⟨r.val + 1, h⟩ then 1 else 0) else 0

/-- The Jordan block `J = λ I + N` in coordinates. -/
private def Jblock (lam : ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  lam • (1 : Matrix (Fin m) (Fin m) ℂ) + shiftN m

variable {m}

private lemma shiftN_mulVec (c : Fin m → ℂ) (r : Fin m) :
    (shiftN m *ᵥ c) r = if h : r.val + 1 < m then c ⟨r.val + 1, h⟩ else 0 := by
  simp only [shiftN, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h
  · simp [ite_mul]
  · simp

private lemma shiftN_pow_mulVec (l : ℕ) (c : Fin m → ℂ) (r : Fin m) :
    (shiftN m ^ l *ᵥ c) r
      = if h : r.val + l < m then c ⟨r.val + l, h⟩ else 0 := by
  induction l generalizing c r with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, add_zero]
    rw [dif_pos r.isLt]
  | succ l ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftN_mulVec]
    by_cases hstep : r.val + 1 < m
    · rw [dif_pos hstep, ih]
      by_cases hfull : r.val + (l + 1) < m
      · have hshift : (⟨r.val + 1, hstep⟩ : Fin m).val + l < m := by
          simp only; omega
        rw [dif_pos hshift, dif_pos hfull]
        exact congrArg c (Fin.ext (by simp only; omega))
      · have hshift : ¬ ((⟨r.val + 1, hstep⟩ : Fin m).val + l < m) := by
          simp only; omega
        rw [dif_neg hshift, dif_neg hfull]
    · rw [dif_neg hstep]
      have hfull : ¬ (r.val + (l + 1) < m) := by omega
      rw [dif_neg hfull]

private lemma shiftN_pow_eq_zero {l : ℕ} (hl : m ≤ l) : shiftN m ^ l = 0 := by
  ext r s
  have hentry := shiftN_pow_mulVec l (Pi.single s (1 : ℂ)) r
  rw [Matrix.mulVec_single_one] at hentry
  have hrange : ¬ (r.val + l < m) := by omega
  rw [dif_neg hrange] at hentry
  simpa using hentry

private lemma Jblock_mulVec (c : Fin m → ℂ) (r : Fin m) :
    (Jblock lam m *ᵥ c) r
      = lam * c r + if h : r.val + 1 < m then c ⟨r.val + 1, h⟩ else 0 := by
  simp only [Jblock, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftN_mulVec]

/-- Binomial expansion of `(x + y)^k` truncated by nilpotency of `x`. -/
private lemma add_pow_nilpotent {R : Type*} [Ring R] {x y : R} (h : Commute x y)
    {m : ℕ} (hx : x ^ m = 0) (k : ℕ) :
    (x + y) ^ k = ∑ j ∈ range m, k.choose j • (x ^ j * y ^ (k - j)) := by
  rw [h.add_pow]
  have hlhs_extended : ∑ j ∈ range (k + 1), x ^ j * y ^ (k - j) * (k.choose j : R)
      = ∑ j ∈ range (k + 1 + m), k.choose j • (x ^ j * y ^ (k - j)) := by
    rw [Finset.sum_subset (Finset.range_mono (Nat.le_add_right _ _))]
    · exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul']
    · intro j hj hj'
      rw [Finset.mem_range] at hj hj'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hrhs_extended : ∑ j ∈ range m, k.choose j • (x ^ j * y ^ (k - j))
      = ∑ j ∈ range (k + 1 + m), k.choose j • (x ^ j * y ^ (k - j)) := by
    rw [Finset.sum_subset (Finset.range_mono (Nat.le_add_left _ _))]
    intro j hj hj'
    rw [Finset.mem_range] at hj hj'
    rw [pow_eq_zero_of_le (by omega) hx]
    simp
  rw [hlhs_extended, hrhs_extended]

/-! #### Case `|λ| > 1`: bounded inverse powers -/

/-- The explicit inverse of the block: `J⁻¹ = λ⁻¹ ∑_{l<m} (−λ⁻¹N)ˡ`. -/
private noncomputable def Jinv (lam : ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  lam⁻¹ • ∑ l ∈ range m, (-lam⁻¹ • shiftN m) ^ l

/-- The rescaled shift `-λ⁻¹N` is nilpotent of order `m`. -/
private lemma neg_inv_smul_shiftN_nilpotent :
    (-lam⁻¹ • shiftN m) ^ m = 0 := by
  rw [_root_.smul_pow, shiftN_pow_eq_zero (le_refl m), smul_zero]

private lemma Jblock_mul_Jinv (hlam : lam ≠ 0) : Jblock lam m * Jinv lam m = 1 := by
  set x : Matrix (Fin m) (Fin m) ℂ := -lam⁻¹ • shiftN m with hx
  have hJ : Jblock lam m = lam • (1 - x) := by
    rw [hx, Jblock, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hlam, neg_smul,
      one_smul, sub_neg_eq_add]
  have hxm : x ^ m = 0 := by rw [hx]; exact neg_inv_smul_shiftN_nilpotent lam
  rw [hJ, Jinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam,
    one_smul, mul_neg_geom_sum, hxm, sub_zero]

private lemma Jinv_pow_mul_Jblock_pow (hlam : lam ≠ 0) (k : ℕ) :
    Jinv lam m ^ k * Jblock lam m ^ k = 1 := by
  have hright_inv := Jblock_mul_Jinv lam (m := m) hlam
  have hleft_inv : Jinv lam m * Jblock lam m = 1 := mul_eq_one_comm.mp hright_inv
  have hcomm : Commute (Jinv lam m) (Jblock lam m) := by
    unfold Commute SemiconjBy
    rw [hright_inv, hleft_inv]
  rw [← hcomm.mul_pow, hleft_inv, one_pow]

/-- `λ J⁻¹ = 1 + X` with `X` nilpotent of order `m`. -/
private lemma exists_nilpotent_of_Jinv (hlam : lam ≠ 0) :
    ∃ X : Matrix (Fin m) (Fin m) ℂ, X ^ m = 0 ∧ lam • Jinv lam m = 1 + X := by
  set x : Matrix (Fin m) (Fin m) ℂ := -lam⁻¹ • shiftN m with hx
  have hxm : x ^ m = 0 := by rw [hx]; exact neg_inv_smul_shiftN_nilpotent lam
  rcases Nat.eq_zero_or_pos m with hm | hm
  · refine ⟨0, ?_, ?_⟩
    · subst hm; exact Subsingleton.elim _ _
    · subst hm; exact Subsingleton.elim _ _
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨x * ∑ l ∈ range m', x ^ l, ?_, ?_⟩
    · have hc : Commute x (∑ l ∈ range m', x ^ l) :=
        Commute.sum_right _ _ x fun l _ => (Commute.refl x).pow_right l
      rw [hc.mul_pow, hxm, zero_mul]
    · have hs : ∑ l ∈ range (m' + 1), x ^ l = ∑ l ∈ range m', x ^ (l + 1) + x ^ 0 :=
        Finset.sum_range_succ' _ _
      rw [Jinv, smul_smul, mul_inv_cancel₀ hlam, one_smul, hs, pow_zero, Finset.mul_sum,
        add_comm (∑ l ∈ range m', x ^ (l + 1)) 1]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [pow_succ']

/-- Polynomial growth of the powers of `1 + X` for `X` nilpotent of order
`m`, in the form the paper needs: `‖(1+X)ᵏ w‖ ≤ (k+1)^{m-1} K ‖w‖`. -/
private lemma norm_one_add_pow_mulVec_le (X : Matrix (Fin m) (Fin m) ℂ) (hX : X ^ m = 0)
    (k : ℕ) (w : Fin m → ℂ) :
    ‖(1 + X) ^ k *ᵥ w‖
      ≤ ((k : ℝ) + 1) ^ (m - 1) * (∑ j ∈ range m, ‖X ^ j‖) * ‖w‖ := by
  rw [add_comm, add_pow_nilpotent (Commute.one_right X) hX k]
  simp only [one_pow, mul_one]
  rw [Matrix.sum_mulVec]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [Matrix.smul_mulVec]
  refine norm_nsmul_le.trans ?_
  have hk : ((k.choose j : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ (m - 1) := by
    calc ((k.choose j : ℕ) : ℝ) ≤ ((k ^ j : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_pow k j
      _ = (k : ℝ) ^ j := by push_cast; rfl
      _ ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ ≤ ((k : ℝ) + 1) ^ (m - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hnorm_mulVec : ‖X ^ j *ᵥ w‖ ≤ ‖X ^ j‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec _ _
  calc ((k.choose j : ℕ) : ℝ) * ‖X ^ j *ᵥ w‖
      ≤ ((k : ℝ) + 1) ^ (m - 1) * (‖X ^ j‖ * ‖w‖) :=
        mul_le_mul hk hnorm_mulVec (norm_nonneg _) (by positivity)
    _ = ((k : ℝ) + 1) ^ (m - 1) * ‖X ^ j‖ * ‖w‖ := by ring

/-! #### Case `|λ| = 1`: binomial expansion and per-coordinate polynomials -/

/-- The shifted coordinate `c_{r+j}` (zero past the block): `(Nʲc)_r`. -/
private def shifted (c : Fin m → ℂ) (r : Fin m) (j : ℕ) : ℂ :=
  if h : r.val + j < m then c ⟨r.val + j, h⟩ else 0

private lemma shifted_zero (c : Fin m → ℂ) (r : Fin m) : shifted c r 0 = c r := by
  simp [shifted]

/-- Coordinates of the block powers, the paper's
`Jᵏv = ∑_{j<m} C(k,j) λ^{k-j} Nʲv`. -/
private lemma Jblock_pow_mulVec_apply (c : Fin m → ℂ) (r : Fin m) (k : ℕ) :
    (Jblock lam m ^ k *ᵥ c) r
      = ∑ j ∈ range m, (k.choose j : ℂ) * lam ^ (k - j) * shifted c r j := by
  have hc : Commute (shiftN m) (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    (Commute.one_right _).smul_right lam
  rw [Jblock, add_comm, add_pow_nilpotent hc (shiftN_pow_eq_zero (le_refl m)) k,
    Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mulVec, _root_.smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, shiftN_pow_mulVec,
    smul_eq_mul, nsmul_eq_mul]
  simp only [shifted]
  ring

/-- The paper's per-coordinate polynomial
`q_r(k) := ∑_{j ≤ m-r-1} C(k,j) λ⁻ʲ (Nʲv)_r`, written with `descPochhammer`
so that `q_r` is a genuine polynomial in `k`. -/
private noncomputable def coordPolyJ (c : Fin m → ℂ) (r : Fin m) : ℂ[X] :=
  ∑ j ∈ range m,
    C (lam⁻¹ ^ j * shifted c r j / (j.factorial : ℂ)) * descPochhammer ℂ j

private lemma coordPolyJ_natDegree_le (c : Fin m → ℂ) (r : Fin m) :
    (coordPolyJ lam c r).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  omega

private lemma coordPolyJ_eval_nat (c : Fin m → ℂ) (r : Fin m) (k : ℕ) :
    (coordPolyJ lam c r).eval (k : ℂ)
      = ∑ j ∈ range m, (k.choose j : ℂ) * lam⁻¹ ^ j * shifted c r j := by
  simp only [coordPolyJ, eval_finset_sum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

private lemma coordPolyJ_eval_zero (c : Fin m → ℂ) (r : Fin m) :
    (coordPolyJ lam c r).eval 0 = c r := by
  have h := coordPolyJ_eval_nat lam c r 0
  rw [Nat.cast_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp [shifted_zero]
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Nat.choose_zero_succ]
  · intro habs
    exact absurd (Finset.mem_range.mpr r.pos) habs

/-- `(Jᵏc)_r = λᵏ q_r(k)`. -/
private lemma Jblock_pow_mulVec_apply_eq (hlam : lam ≠ 0) (c : Fin m → ℂ) (r : Fin m) (k : ℕ) :
    (Jblock lam m ^ k *ᵥ c) r = lam ^ k * (coordPolyJ lam c r).eval (k : ℂ) := by
  rw [Jblock_pow_mulVec_apply, coordPolyJ_eval_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt j k with hjk | hjk
  · rw [pow_sub₀ lam hlam hjk, inv_pow]
    ring
  · rw [Nat.choose_eq_zero_of_lt hjk]
    simp

end Block

/-! ### The Jordan chain basis: block coordinates and the chain recursion -/

section Chain

open LinearSystems.JordanNormalForm

/-- Equality in `Σ i, Fin (size i)` is equality of labels and of values. -/
private lemma sigma_fin_eq_iff {ι : Type} (size : ι → ℕ) {i i' : ι} {a : Fin (size i)}
    {b : Fin (size i')} :
    (⟨i, a⟩ : Σ i, Fin (size i)) = ⟨i', b⟩ ↔ i = i' ∧ a.val = b.val := by
  constructor
  · intro h
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.mp h
    exact ⟨rfl, congrArg Fin.val (eq_of_heq hab)⟩
  · rintro ⟨rfl, hab⟩
    rw [Fin.ext hab]

variable {n : ℕ} {f : Module.End ℂ (Fin n → ℂ)} (jb : JordanChainBasis f)

/-- The chain predecessor index `⟨i, j-1⟩` (junk at `j = 0`). -/
private def chainPred (s : Σ i : jb.ι, Fin (jb.size i)) : Σ i : jb.ι, Fin (jb.size i) :=
  ⟨s.1, ⟨s.2.val - 1, lt_of_le_of_lt (Nat.sub_le s.2.val 1) s.2.isLt⟩⟩

private lemma chainPred_eq_iff (s : Σ i : jb.ι, Fin (jb.size i)) (i : jb.ι) (j : Fin (jb.size i)) :
    chainPred jb s = ⟨i, j⟩ ↔ s.1 = i ∧ s.2.val - 1 = j.val := by
  unfold chainPred
  exact sigma_fin_eq_iff _

/-- The chain relation with the `j = 0` case written as a scalar. -/
private lemma chain' (s : Σ i : jb.ι, Fin (jb.size i)) :
    f (jb.basis s) = jb.eigenvalue s.1 • jb.basis s
      + (if s.2.val = 0 then (0:ℂ) else 1) • jb.basis (chainPred jb s) := by
  obtain ⟨i, j⟩ := s
  rw [jb.chain i j]
  by_cases h : j.val = 0
  · simp [h]
  · simp [h, chainPred]

/-- Block-`i` coordinates of `v` in the chain basis: the paper's `w = Ξ⁻¹v`
restricted to the block. -/
private noncomputable def blockCoord (i : jb.ι) (v : Fin n → ℂ) : Fin (jb.size i) → ℂ :=
  fun j => jb.basis.repr v ⟨i, j⟩

/-- **The chain recursion in coordinates**: `(f v)_{i,j} = λᵢ v_{i,j} + v_{i,j+1}`. -/
private lemma repr_apply_chain (v : Fin n → ℂ) (i : jb.ι) (j : Fin (jb.size i)) :
    jb.basis.repr (f v) ⟨i, j⟩
      = jb.eigenvalue i * jb.basis.repr v ⟨i, j⟩
        + (if h : j.val + 1 < jb.size i then jb.basis.repr v ⟨i, ⟨j.val + 1, h⟩⟩
            else 0) := by
  classical
  set c := jb.basis.repr v
  have hv : v = ∑ s, c s • jb.basis s := (jb.basis.sum_repr v).symm
  -- Stage 1: expand f v in the chain basis
  have hrepr_expand : jb.basis.repr (f v) ⟨i, j⟩
      = ∑ s, c s * (jb.eigenvalue s.1 * (if s = ⟨i, j⟩ then 1 else 0)
          + (if s.2.val = 0 then (0:ℂ) else 1)
              * (if chainPred jb s = ⟨i, j⟩ then 1 else 0)) := by
    conv_lhs => rw [hv, map_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_smul, chain' jb s, map_add, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  -- Stage 2: the diagonal (eigenvalue) term picks out λᵢ c_{i,j}
  have hdiag : ∑ s, c s * (jb.eigenvalue s.1 * (if s = ⟨i, j⟩ then 1 else 0))
      = jb.eigenvalue i * c ⟨i, j⟩ := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  -- Stage 3: the chain (predecessor) term picks out c_{i,j+1}
  have hpred : ∑ s, c s * ((if s.2.val = 0 then (0:ℂ) else 1)
        * (if chainPred jb s = ⟨i, j⟩ then 1 else 0))
      = if h : j.val + 1 < jb.size i then c ⟨i, ⟨j.val + 1, h⟩⟩ else 0 := by
    by_cases h : j.val + 1 < jb.size i
    · rw [dif_pos h, Finset.sum_eq_single (⟨i, ⟨j.val + 1, h⟩⟩ : Σ i, Fin (jb.size i))]
      · have hnonzero_idx : ¬ ((⟨i, ⟨j.val + 1, h⟩⟩ : Σ i, Fin (jb.size i)).2.val = 0) := by simp
        have hpred_eq : chainPred jb ⟨i, ⟨j.val + 1, h⟩⟩ = ⟨i, j⟩ := by
          rw [chainPred_eq_iff]
          exact ⟨rfl, by simp⟩
        rw [if_neg hnonzero_idx, if_pos hpred_eq]
        ring
      · rintro ⟨i', j'⟩ _ hne
        by_cases hbase : j'.val = 0
        · rw [if_pos hbase]
          ring
        · rw [if_neg hbase, if_neg]
          · ring
          intro heq
          apply hne
          obtain ⟨hi, hj⟩ := (chainPred_eq_iff jb _ i j).mp heq
          simp only at hi hj
          subst hi
          rw [sigma_fin_eq_iff]
          exact ⟨rfl, by simp only; omega⟩
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg h]
      refine Finset.sum_eq_zero ?_
      rintro ⟨i', j'⟩ _
      by_cases hbase : j'.val = 0
      · rw [if_pos hbase]
        ring
      · rw [if_neg hbase, if_neg]
        · ring
        intro heq
        obtain ⟨hi, hj⟩ := (chainPred_eq_iff jb _ i j).mp heq
        simp only at hi hj
        subst hi
        have := j'.isLt
        omega
  rw [hrepr_expand, Finset.sum_congr rfl (fun s _ => mul_add (c s) _ _), Finset.sum_add_distrib,
    hdiag, hpred]

/-- The block coordinates of `f v`: one Jordan block acting. -/
private lemma blockCoord_apply_f (v : Fin n → ℂ) (i : jb.ι) :
    blockCoord jb i (f v)
      = Jblock (jb.eigenvalue i) (jb.size i) *ᵥ blockCoord jb i v := by
  funext j
  rw [Jblock_mulVec]
  simp only [blockCoord]
  exact repr_apply_chain jb v i j

/-- **Block-diagonal powers**: `(fᵏ v)_i = Jᵢᵏ v_i`. -/
private lemma blockCoord_pow (v : Fin n → ℂ) (i : jb.ι) (k : ℕ) :
    blockCoord jb i ((f ^ k) v)
      = Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, blockCoord_apply_f, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- Every block eigenvalue is an eigenvalue (the chain starts at an eigenvector). -/
private lemma eigenvalue_mem_spectrum (i : jb.ι) : jb.eigenvalue i ∈ spectrum ℂ f := by
  have hj : (0 : ℕ) < jb.size i := jb.positive_size i
  have hchain := jb.chain i ⟨0, hj⟩
  simp only [if_true, add_zero] at hchain
  refine Module.End.HasEigenvalue.mem_spectrum
    (Module.End.hasEigenvalue_of_hasEigenvector (x := jb.basis ⟨i, ⟨0, hj⟩⟩)
      ⟨?_, jb.basis.ne_zero _⟩)
  exact Module.End.mem_eigenspace_iff.mpr hchain

end Chain

/-! ### The paper's norms over `ℂ`: Euclidean vectors and the ℓ² operator norm

The paper measures complex vectors in the Euclidean norm and matrices in the
induced operator norm (`‖Ξ‖`, `σ̲(Ξ)`, `‖J⁻ᵏ‖`). Mathlib's `EuclideanSpace ℂ ι`
and its scoped `Matrix.Norms.L2Operator` instance are those norms; `cnorm₂`
below is the Euclidean norm read on a plain function. -/

section EuclidC

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Euclidean norm `‖x‖₂ = √Σ|xᵢ|²` of a complex vector. -/
noncomputable def cnorm₂ (x : ι → ℂ) : ℝ := ‖(EuclideanSpace.equiv ι ℂ).symm x‖

omit [DecidableEq ι] in
lemma cnorm₂_nonneg (x : ι → ℂ) : 0 ≤ cnorm₂ x := norm_nonneg _

omit [DecidableEq ι] in
lemma cnorm₂_sq (x : ι → ℂ) : cnorm₂ x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  unfold cnorm₂
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- **The ℓ² operator norm** `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂/‖x‖₂` — the paper's
matrix norm — as the operator norm of `A` acting on Euclidean space (this is
Mathlib's `Matrix.l2_opNorm_def`, spelled out because this file's ambient
matrix norm is the `ℓ∞` one). -/
noncomputable def opNormC (A : Matrix ι κ ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A‖

omit [DecidableEq ι] in
lemma opNormC_nonneg (A : Matrix ι κ ℂ) : 0 ≤ opNormC A := norm_nonneg _

omit [DecidableEq ι] in
/-- `‖Mx‖₂ ≤ ‖M‖₂‖x‖₂`. -/
lemma cnorm₂_mulVec_le (A : Matrix ι κ ℂ) (x : κ → ℂ) :
    cnorm₂ (A *ᵥ x) ≤ opNormC A * cnorm₂ x :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm
    ((EuclideanSpace.equiv κ ℂ).symm x)

omit [DecidableEq ι] in
/-- The operator norm is the least Lipschitz constant. -/
lemma opNormC_le_of_forall (A : Matrix ι κ ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : κ → ℂ, cnorm₂ (A *ᵥ x) ≤ c * cnorm₂ x) : opNormC A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun v => h ((EuclideanSpace.equiv κ ℂ) v)

omit [DecidableEq ι] in
lemma opNormC_pos_of_mulVec_ne_zero (A : Matrix ι κ ℂ) {x : κ → ℂ} (hx : A *ᵥ x ≠ 0) :
    0 < opNormC A := by
  -- Stage 1: suppose ‖A‖ = 0 and derive ‖Ax‖₂ = 0
  by_contra hle
  push_neg at hle
  have hnorm_zero : opNormC A = 0 := le_antisymm hle (opNormC_nonneg _)
  have hbound := cnorm₂_mulVec_le A x
  rw [hnorm_zero, zero_mul] at hbound
  have hcnorm_zero : cnorm₂ (A *ᵥ x) = 0 := le_antisymm hbound (cnorm₂_nonneg _)
  -- Stage 2: ‖Ax‖₂ = 0 implies every coordinate is zero
  apply hx
  have hsq_sum := cnorm₂_sq (A *ᵥ x)
  rw [hcnorm_zero] at hsq_sum
  have hcoord_zero : ∀ i, ‖(A *ᵥ x) i‖ ^ 2 = 0 := by
    intro i
    have hsq_eq : (0:ℝ) = ∑ i, ‖(A *ᵥ x) i‖ ^ 2 := by simpa using hsq_sum
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq_eq.symm i
      (Finset.mem_univ i)
  funext i
  have := hcoord_zero i
  simpa using this

omit [DecidableEq ι] in
/-- `‖x‖∞ ≤ ‖x‖₂`. -/
lemma norm_le_cnorm₂ (x : ι → ℂ) : ‖x‖ ≤ cnorm₂ x := by
  refine (pi_norm_le_iff_of_nonneg (cnorm₂_nonneg x)).mpr fun i => ?_
  have h := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm x) i
  exact h

omit [DecidableEq ι] in
/-- `‖x‖₂ ≤ √|ι|·‖x‖∞`. -/
lemma cnorm₂_le_sqrt_card_mul_norm (x : ι → ℂ) :
    cnorm₂ x ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
  have hsq_bound : cnorm₂ x ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    rw [cnorm₂_sq]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have := norm_le_pi_norm x i
            exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq_rhs : (Real.sqrt (Fintype.card ι : ℝ) * ‖x‖) ^ 2 = (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact pow_le_pow_iff_left₀ (cnorm₂_nonneg x) (by positivity) two_ne_zero
    |>.mp (by rw [hsq_rhs]; exact hsq_bound)

end EuclidC

/-! ### The paper's per-block constants, in the paper's norms -/

section BlockEuclid

variable (lam : ℂ) {m : ℕ}

/-- **The paper's `c_λ := sup_{k≥0}‖J⁻ᵏ‖`** (ℓ² operator norm). -/
private noncomputable def cLam (m : ℕ) : ℝ := ⨆ k : ℕ, opNormC (Jinv lam m ^ k)

/-- `‖J⁻ᵏ‖` is bounded (the null sequence of the paper: the powers converge
to zero), so the supremum `c_λ` is finite and dominates every `‖J⁻ᵏ‖`. -/
private lemma bddAbove_norm_Jinv_pow (hlam : 1 < ‖lam‖) :
    BddAbove (Set.range fun k : ℕ => opNormC (Jinv lam m ^ k)) := by
  -- Stage 1: set up the nilpotent decomposition and decay rate q = ‖λ‖⁻¹ < 1
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    norm_num at hlam
  obtain ⟨X, hXm, hX⟩ := exists_nilpotent_of_Jinv lam (m := m) hlam0
  set K : ℝ := ∑ j ∈ range m, ‖X ^ j‖
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set q : ℝ := ‖lam‖⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hlam
  -- Stage 2: the envelope a(k) = qᵏ · (k+1)^{m-1} · K tends to zero
  set a : ℕ → ℝ := fun k => q ^ k * (((k : ℝ) + 1) ^ (m - 1) * K) with ha
  have hlim : Tendsto a atTop (𝓝 0) := by
    have htend_poly_geom := tendsto_pow_const_mul_const_pow_of_abs_lt_one (m - 1)
      (by rw [abs_of_pos hq0]; exact hq1)
    have htend_scaled := (htend_poly_geom.comp (tendsto_add_atTop_nat 1)).const_mul (K * q⁻¹)
    rw [mul_zero] at htend_scaled
    refine htend_scaled.congr fun k => ?_
    simp only [Function.comp_def, ha]
    push_cast
    rw [pow_succ]
    field_simp
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  have hMk : ∀ k, a k ≤ M := fun k => hM ⟨k, rfl⟩
  have ha0 : ∀ k, 0 ≤ a k := fun k => by rw [ha]; positivity
  -- Stage 3: the sup-norm bound ‖J⁻ᵏx‖∞ ≤ a(k)‖x‖∞
  have hkey : ∀ (k : ℕ) (x : Fin m → ℂ), ‖Jinv lam m ^ k *ᵥ x‖ ≤ a k * ‖x‖ := by
    intro k x
    have hinv_pow : Jinv lam m ^ k = lam⁻¹ ^ k • (1 + X) ^ k := by
      calc Jinv lam m ^ k = (lam⁻¹ ^ k * lam ^ k) • Jinv lam m ^ k := by
            rw [← mul_pow, inv_mul_cancel₀ hlam0, one_pow, one_smul]
        _ = lam⁻¹ ^ k • (lam • Jinv lam m) ^ k := by rw [_root_.smul_pow, smul_smul]
        _ = lam⁻¹ ^ k • (1 + X) ^ k := by rw [hX]
    rw [hinv_pow, Matrix.smul_mulVec, norm_smul, norm_pow, norm_inv]
    have hpoly_bound := norm_one_add_pow_mulVec_le X hXm k x
    calc ‖lam‖⁻¹ ^ k * ‖(1 + X) ^ k *ᵥ x‖
        ≤ ‖lam‖⁻¹ ^ k * (((k:ℝ) + 1) ^ (m - 1) * K * ‖x‖) :=
          mul_le_mul_of_nonneg_left hpoly_bound (by positivity)
      _ = a k * ‖x‖ := by rw [ha, hq]; ring
  -- Stage 4: transfer ‖·‖∞ bound to ℓ² operator norm via √|ι|
  refine ⟨Real.sqrt (Fintype.card (Fin m) : ℝ) * M, ?_⟩
  rintro y ⟨k, rfl⟩
  refine opNormC_le_of_forall _ (by
    have hM_nonneg : 0 ≤ M := (ha0 0).trans (hMk 0)
    positivity) fun x => ?_
  calc cnorm₂ (Jinv lam m ^ k *ᵥ x)
      ≤ Real.sqrt (Fintype.card (Fin m) : ℝ) * ‖Jinv lam m ^ k *ᵥ x‖ :=
        cnorm₂_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt (Fintype.card (Fin m) : ℝ) * (a k * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hkey k x) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card (Fin m) : ℝ) * (M * cnorm₂ x) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact mul_le_mul (hMk k) (norm_le_cnorm₂ x) (norm_nonneg _)
          ((ha0 k).trans (hMk k))
    _ = Real.sqrt (Fintype.card (Fin m) : ℝ) * M * cnorm₂ x := by ring

private lemma norm_Jinv_pow_le_cLam (hlam : 1 < ‖lam‖) (k : ℕ) :
    opNormC (Jinv lam m ^ k) ≤ cLam lam m :=
  le_ciSup (bddAbove_norm_Jinv_pow lam hlam) k

/-- `c_λ ≥ ‖J⁻⁰‖ = 1` on a nonempty block. -/
private lemma one_le_cLam (hlam : 1 < ‖lam‖) (hm : 0 < m) : 1 ≤ cLam lam m := by
  refine le_trans ?_ (norm_Jinv_pow_le_cLam lam hlam 0)
  rw [pow_zero]
  set x : Fin m → ℂ := Pi.single ⟨0, hm⟩ 1 with hx
  have hunit_vec : cnorm₂ x = 1 := by
    have hsq := cnorm₂_sq x
    have hsum_eq : ∑ i, ‖x i‖ ^ 2 = 1 := by
      rw [hx, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq] at hsq
    have hnonneg := cnorm₂_nonneg x
    nlinarith
  have hbound := cnorm₂_mulVec_le (1 : Matrix (Fin m) (Fin m) ℂ) x
  rw [Matrix.one_mulVec, hunit_vec, mul_one] at hbound
  exact hbound

/-- **Paper, blocks with `|λ| > 1`, literally**: `‖v‖ = ‖J⁻ᵏJᵏv‖ ≤ c_λ‖Jᵏv‖`
for every `k`, hence `Σ_{k<T}‖Jᵏv‖² ≥ c_λ⁻²T‖v‖²`, in the Euclidean norm. -/
private theorem block_growth_of_one_lt' (hlam : 1 < ‖lam‖) (hm : 0 < m) (w : Fin m → ℂ) (T : ℕ) :
    (cLam lam m)⁻¹ ^ 2 * T * cnorm₂ w ^ 2
      ≤ ∑ k ∈ range T, cnorm₂ (Jblock lam m ^ k *ᵥ w) ^ 2 := by
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    norm_num at hlam
  have hc1 := one_le_cLam lam hlam hm
  have hc0 : 0 < cLam lam m := by linarith
  -- Stage 1: each power satisfies ‖w‖ ≤ c_λ ‖Jᵏw‖ via the inverse
  have hkey : ∀ k, cnorm₂ w ≤ cLam lam m * cnorm₂ (Jblock lam m ^ k *ᵥ w) := by
    intro k
    have hinv_recover : w = Jinv lam m ^ k *ᵥ (Jblock lam m ^ k *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Jinv_pow_mul_Jblock_pow lam hlam0, Matrix.one_mulVec]
    calc cnorm₂ w = cnorm₂ (Jinv lam m ^ k *ᵥ (Jblock lam m ^ k *ᵥ w)) := by
          conv_lhs => rw [hinv_recover]
      _ ≤ opNormC (Jinv lam m ^ k) * cnorm₂ (Jblock lam m ^ k *ᵥ w) := cnorm₂_mulVec_le _ _
      _ ≤ cLam lam m * cnorm₂ (Jblock lam m ^ k *ᵥ w) :=
          mul_le_mul_of_nonneg_right (norm_Jinv_pow_le_cLam lam hlam k) (cnorm₂_nonneg _)
  -- Stage 2: square and rearrange to get a per-term lower bound
  have hterm : ∀ k ∈ range T,
      (cLam lam m)⁻¹ ^ 2 * cnorm₂ w ^ 2 ≤ cnorm₂ (Jblock lam m ^ k *ᵥ w) ^ 2 := by
    intro k _
    have hnorm_le := hkey k
    have hsq_le : cnorm₂ w ^ 2 ≤ (cLam lam m * cnorm₂ (Jblock lam m ^ k *ᵥ w)) ^ 2 :=
      pow_le_pow_left₀ (cnorm₂_nonneg _) hnorm_le 2
    rw [mul_pow] at hsq_le
    rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith
  calc (cLam lam m)⁻¹ ^ 2 * T * cnorm₂ w ^ 2
      = ∑ _k ∈ range T, (cLam lam m)⁻¹ ^ 2 * cnorm₂ w ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **Paper, blocks with `|λ| = 1`, literally** (Euclidean norm): `γ_{m−1}`
from eq:polysample, summed over the coordinates. -/
private theorem block_growth_of_norm_eq_one' (hlam : ‖lam‖ = 1) (w : Fin m → ℂ) (T : ℕ)
    (hT : 1 ≤ T) :
    samplingConstPaper (m - 1) * T * cnorm₂ w ^ 2
      ≤ ∑ k ∈ range T, cnorm₂ (Jblock lam m ^ k *ᵥ w) ^ 2 := by
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    norm_num at hlam
  have hcoord : ∀ (k : ℕ) (r : Fin m),
      ‖(Jblock lam m ^ k *ᵥ w) r‖ = ‖(coordPolyJ lam w r).eval (k : ℂ)‖ := by
    intro k r
    rw [Jblock_pow_mulVec_apply_eq lam hlam0, norm_mul, norm_pow, hlam, one_pow, one_mul]
  simp only [cnorm₂_sq, hcoord]
  rw [Finset.sum_comm]
  have hper : ∀ r : Fin m, samplingConstPaper (m - 1) * T * ‖w r‖ ^ 2
      ≤ ∑ k ∈ range T, ‖(coordPolyJ lam w r).eval (k : ℂ)‖ ^ 2 := by
    intro r
    have h := sum_sq_norm_eval_ge_lagrange (m - 1) (coordPolyJ lam w r)
      (coordPolyJ_natDegree_le lam w r) T hT
    rwa [coordPolyJ_eval_zero] at h
  calc samplingConstPaper (m - 1) * T * ∑ r, ‖w r‖ ^ 2
      = ∑ r, samplingConstPaper (m - 1) * T * ‖w r‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun r _ => hper r

/-- **The paper's block constant**: `c_λ⁻²` for `|λ| > 1`, `γ_{m−1}` for `|λ| = 1`. -/
private noncomputable def blockConst (m : ℕ) : ℝ :=
  open Classical in if 1 < ‖lam‖ then (cLam lam m)⁻¹ ^ 2 else samplingConstPaper (m - 1)

private lemma blockConst_pos (hm : 0 < m) : 0 < blockConst lam m := by
  unfold blockConst
  split_ifs with h
  · have := one_le_cLam lam h hm
    positivity
  · exact samplingConstPaper_pos _

/-- **One Jordan block, the paper's two cases, in the paper's norms.** -/
private theorem block_growth' (hlam : 1 ≤ ‖lam‖) (hm : 0 < m) (w : Fin m → ℂ) (T : ℕ) (hT : 1 ≤ T) :
    blockConst lam m * T * cnorm₂ w ^ 2 ≤ ∑ k ∈ range T, cnorm₂ (Jblock lam m ^ k *ᵥ w) ^ 2 := by
  unfold blockConst
  split_ifs with h
  · exact block_growth_of_one_lt' lam h hm w T
  · push_neg at h
    exact block_growth_of_norm_eq_one' lam (le_antisymm h hlam) w T hT

end BlockEuclid

/-! ### The paper's assembly with `Ξ`, `‖Ξ‖`, `σ̲(Ξ)` -/

section AssemblyEuclid

open LinearSystems.JordanNormalForm

variable {n : ℕ} {f : Module.End ℂ (Fin n → ℂ)} (jb : JordanChainBasis f)

/-- **The paper's `Ξ`**: the matrix whose columns are the Jordan-chain basis
vectors, so that `B = ΞJΞ⁻¹`. -/
private noncomputable def Xi : Matrix (Fin n) (Σ i : jb.ι, Fin (jb.size i)) ℂ :=
  Matrix.of fun r s => jb.basis s r

/-- **`Ξ⁻¹`**: the coordinate map of the chain basis. -/
private noncomputable def XiInv : Matrix (Σ i : jb.ι, Fin (jb.size i)) (Fin n) ℂ :=
  Matrix.of fun s r => jb.basis.repr (Pi.single r 1) s

private lemma XiInv_mulVec (v : Fin n → ℂ) : XiInv jb *ᵥ v = fun s => jb.basis.repr v s := by
  classical
  funext s
  have hv : v = ∑ r, v r • (Pi.single r (1:ℂ) : Fin n → ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hv]
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [Matrix.mulVec, dotProduct, XiInv, Matrix.of_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma Xi_mulVec (c : (Σ i : jb.ι, Fin (jb.size i)) → ℂ) :
    Xi jb *ᵥ c = ∑ s, c s • jb.basis s := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Xi, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

private lemma Xi_mulVec_XiInv (v : Fin n → ℂ) : Xi jb *ᵥ (XiInv jb *ᵥ v) = v := by
  rw [XiInv_mulVec, Xi_mulVec]
  exact jb.basis.sum_repr v

/-- **The paper's `σ̲(Ξ)`**, the smallest singular value of `Ξ`: `‖Ξ⁻¹‖⁻¹`. -/
private noncomputable def sigmaMin : ℝ := (opNormC (XiInv jb))⁻¹

/-- **The paper's `c̲_J`**: the smallest block constant. -/
private noncomputable def cJmin (hne : Nonempty jb.ι) : ℝ :=
  haveI := hne
  Finset.univ.inf' Finset.univ_nonempty fun i => blockConst (jb.eigenvalue i) (jb.size i)

/-- **The paper's `c_B = (σ̲(Ξ)²/‖Ξ‖²)·c̲_J`.** -/
private noncomputable def cB (hne : Nonempty jb.ι) : ℝ :=
  sigmaMin jb ^ 2 / opNormC (Xi jb) ^ 2 * cJmin jb hne

private lemma cJmin_le (hne : Nonempty jb.ι) (i : jb.ι) :
    cJmin jb hne ≤ blockConst (jb.eigenvalue i) (jb.size i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

private lemma cJmin_pos (hne : Nonempty jb.ι) :
    0 < cJmin jb hne := by
  haveI := hne
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := jb.ι))
    fun i => blockConst (jb.eigenvalue i) (jb.size i)
  unfold cJmin
  rw [hi]
  exact blockConst_pos _ (jb.positive_size i)

private lemma norm_Xi_pos (hne : Nonempty jb.ι) : 0 < opNormC (Xi jb) := by
  obtain ⟨i⟩ := hne
  set s : Σ i : jb.ι, Fin (jb.size i) := ⟨i, ⟨0, jb.positive_size i⟩⟩
  refine opNormC_pos_of_mulVec_ne_zero (Xi jb) (x := Pi.single s 1) ?_
  rw [Xi_mulVec]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact jb.basis.ne_zero s

private lemma norm_XiInv_pos (hne : Nonempty jb.ι) : 0 < opNormC (XiInv jb) := by
  obtain ⟨i⟩ := hne
  set s : Σ i : jb.ι, Fin (jb.size i) := ⟨i, ⟨0, jb.positive_size i⟩⟩
  refine opNormC_pos_of_mulVec_ne_zero (XiInv jb) (x := jb.basis s) ?_
  rw [XiInv_mulVec]
  intro h
  have := congrFun h s
  simp [Module.Basis.repr_self] at this

private lemma cB_pos (hne : Nonempty jb.ι) : 0 < cB jb hne := by
  unfold cB sigmaMin
  have hXi_pos := norm_Xi_pos jb hne
  have hXiInv_pos := norm_XiInv_pos jb hne
  have hcJ_pos := cJmin_pos jb hne
  positivity

/-- The chain coordinates of `v` split over the blocks: `‖Ξ⁻¹v‖₂² = Σᵢ‖vᵢ‖₂²`. -/
private lemma cnorm₂_XiInv_sq (v : Fin n → ℂ) :
    cnorm₂ (XiInv jb *ᵥ v) ^ 2 = ∑ i, cnorm₂ (blockCoord jb i v) ^ 2 := by
  rw [cnorm₂_sq, XiInv_mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cnorm₂_sq]
  rfl

/-- **`eq:gramian` by the paper's proof, with the paper's constant**, on a given
Jordan-chain basis: `Σ_{k<T}‖Bᵏv‖₂² ≥ c_B·T·‖v‖₂²` with
`c_B = (σ̲(Ξ)²/‖Ξ‖²)·c̲_J`. -/
private theorem gramian_growth_of_chain_basis (hne : Nonempty jb.ι) (hf : ∀ μ ∈ spectrum ℂ f, 1 ≤ ‖μ‖)
    (v : Fin n → ℂ) (T : ℕ) (hT : 1 ≤ T) :
    cB jb hne * T * cnorm₂ v ^ 2 ≤ ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2 := by
  classical
  -- `w := Ξ⁻¹v`, `‖v‖ ≤ ‖Ξ‖‖w‖`
  set w := XiInv jb *ᵥ v with hw
  have hvw : cnorm₂ v ≤ opNormC (Xi jb) * cnorm₂ w := by
    conv_lhs => rw [← Xi_mulVec_XiInv jb v]
    exact cnorm₂_mulVec_le _ _
  -- Stage 1: relate powers of f to block-diagonal powers via Ξ⁻¹
  have hstep : ∀ k, ∑ i, cnorm₂ (Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v) ^ 2
      ≤ opNormC (XiInv jb) ^ 2 * cnorm₂ ((f ^ k) v) ^ 2 := by
    intro k
    have hsum_eq : ∑ i, cnorm₂ (Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v) ^ 2
        = cnorm₂ (XiInv jb *ᵥ (f ^ k) v) ^ 2 := by
      rw [cnorm₂_XiInv_sq jb]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [blockCoord_pow jb]
    rw [hsum_eq, ← mul_pow]
    exact pow_le_pow_left₀ (cnorm₂_nonneg _) (cnorm₂_mulVec_le _ _) 2
  -- Stage 2: per-block growth bounded by the block minimum c̲_J
  have hblk : ∀ i, cJmin jb hne * T * cnorm₂ (blockCoord jb i v) ^ 2
      ≤ ∑ k ∈ range T,
          cnorm₂ (Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v) ^ 2 := by
    intro i
    refine le_trans ?_ (block_growth' _ (hf _ (eigenvalue_mem_spectrum jb i))
      (jb.positive_size i) _ T hT)
    have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cJmin_le jb hne i) hT0)
      (sq_nonneg _)
  have hsum : cJmin jb hne * T * cnorm₂ w ^ 2
      ≤ opNormC (XiInv jb) ^ 2 * ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2 := by
    calc cJmin jb hne * T * cnorm₂ w ^ 2
        = ∑ i, cJmin jb hne * T * cnorm₂ (blockCoord jb i v) ^ 2 := by
          rw [hw, cnorm₂_XiInv_sq jb, Finset.mul_sum]
      _ ≤ ∑ i, ∑ k ∈ range T,
            cnorm₂ (Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v) ^ 2 :=
          Finset.sum_le_sum fun i _ => hblk i
      _ = ∑ k ∈ range T, ∑ i,
            cnorm₂ (Jblock (jb.eigenvalue i) (jb.size i) ^ k *ᵥ blockCoord jb i v) ^ 2 :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ range T, opNormC (XiInv jb) ^ 2 * cnorm₂ ((f ^ k) v) ^ 2 :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = opNormC (XiInv jb) ^ 2 * ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2 := by
          rw [Finset.mul_sum]
  -- Stage 3: assemble c_B = (σ̲(Ξ)²/‖Ξ‖²) c̲_J
  have hXi := norm_Xi_pos jb hne
  have hXiInv := norm_XiInv_pos jb hne
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hsq_v_le : cnorm₂ v ^ 2 ≤ opNormC (Xi jb) ^ 2 * cnorm₂ w ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cnorm₂_nonneg _) hvw 2
  have hscaled_ineq : cJmin jb hne * T * cnorm₂ v ^ 2
      ≤ opNormC (Xi jb) ^ 2 * opNormC (XiInv jb) ^ 2 * ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2 := by
    calc cJmin jb hne * T * cnorm₂ v ^ 2
        ≤ cJmin jb hne * T * (opNormC (Xi jb) ^ 2 * cnorm₂ w ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_v_le (by have := cJmin_pos jb hne; positivity)
      _ = opNormC (Xi jb) ^ 2 * (cJmin jb hne * T * cnorm₂ w ^ 2) := by ring
      _ ≤ opNormC (Xi jb) ^ 2 * (opNormC (XiInv jb) ^ 2 * ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = opNormC (Xi jb) ^ 2 * opNormC (XiInv jb) ^ 2 * ∑ k ∈ range T, cnorm₂ ((f ^ k) v) ^ 2 := by
          ring
  have hnorms_pos : 0 < opNormC (Xi jb) ^ 2 * opNormC (XiInv jb) ^ 2 := by positivity
  have hcB_eq : cB jb hne * T * cnorm₂ v ^ 2
      = (cJmin jb hne * T * cnorm₂ v ^ 2) / (opNormC (Xi jb) ^ 2 * opNormC (XiInv jb) ^ 2) := by
    unfold cB sigmaMin
    field_simp
  rw [hcB_eq, div_le_iff₀ hnorms_pos]
  linarith [hscaled_ineq]

/-- The complexification of a real vector has the same Euclidean norm. -/
private lemma cnorm₂_complexifyVec (v : Fin n → ℝ) : cnorm₂ (complexifyVec v) = norm₂ v := by
  have hcsq := cnorm₂_sq (complexifyVec v)
  have hrsq := norm₂_sq v
  have hsum_eq : ∑ i, ‖complexifyVec v i‖ ^ 2 = v ⬝ᵥ v := by
    simp only [complexifyVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq_eq : cnorm₂ (complexifyVec v) ^ 2 = norm₂ v ^ 2 := by rw [hcsq, hrsq, hsum_eq]
  have habs_eq := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq_eq
  rwa [abs_of_nonneg (cnorm₂_nonneg _), abs_of_nonneg (norm₂_nonneg _)] at habs_eq

/-- **`eq:gramian` by the paper's route, in the paper's Euclidean norm, with the
paper's constant** — for a real matrix: `c_B·T·‖v‖₂² ≤ Σ_{k<T}‖Bᵏv‖₂²` with
`c_B = (σ̲(Ξ)²/‖Ξ‖²)·c̲_J` on a Jordan-chain basis of the
complexification, `c̲_J = min_blocks{c_λ⁻², γ_{m−1}}`, `c_λ = sup_k‖J⁻ᵏ‖`. -/
private theorem gramian_growth_jordan_norm₂' (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) :
    ∃ jb : JordanChainBasis (Matrix.toLin' (complexify B)),
      ∀ (hne : Nonempty jb.ι) (v : Fin n → ℝ) (T : ℕ), 1 ≤ T →
        cB jb hne * T * norm₂ v ^ 2 ≤ ∑ k ∈ Finset.range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
  have hspec : ∀ μ ∈ spectrum ℂ (Matrix.toLin' (complexify B)), 1 ≤ ‖μ‖ := by
    intro μ hμ
    rw [Matrix.spectrum_toLin'] at hμ
    exact hB μ hμ
  obtain ⟨jb⟩ := jordan_normal_form n (Matrix.toLin' (complexify B))
  refine ⟨jb, fun hne v T hT => ?_⟩
  have h := gramian_growth_of_chain_basis jb hne hspec (complexifyVec v) T hT
  rw [cnorm₂_complexifyVec] at h
  refine le_trans h (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply, ← complexify_pow, complexify_mulVec,
    cnorm₂_complexifyVec]

end AssemblyEuclid

/-- **`eq:gramian` by the paper's route, in the paper's Euclidean norm**:
`c_B·T·‖v‖₂² ≤ Σ_{k<T}‖Bᵏv‖₂²`, i.e. `W_T ⪰ c_B·T·I` — the registered
eq:gramian with the paper's constant (`cB`, see
`gramian_growth_jordan_norm₂'`). -/
@[blueprint "eq:gramian"
  (title := "Gramian growth for spectrum outside the open unit disk")
  (latexEnv := "fact")
  (statement := /-- Let $B$ be a square matrix every eigenvalue of which satisfies $\abs{\lambda}
    \geq 1$. Then $W_T \eqbyd \sum_{k<T} (B^k)^*B^k \succeq c_B\, T\, I$ for $T \geq 1$, for some
    $c_B > 0$ depending only on $B$; in particular $\ulambda(W_T) \tends \infty$. The proof is the
    paper's, through the Jordan normal form (\cref{jordan-normal-form}).
      -/)]
theorem gramian_growth_jordan_norm₂ (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ μ ∈ spectrum ℂ (complexify B), 1 ≤ ‖μ‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin n → ℝ) (T : ℕ), 1 ≤ T →
      c * T * norm₂ v ^ 2 ≤ ∑ k ∈ Finset.range T, norm₂ (B ^ k *ᵥ v) ^ 2 := by
  obtain ⟨jb, h⟩ := gramian_growth_jordan_norm₂' B hB
  rcases isEmpty_or_nonempty jb.ι with hemp | hne
  · -- the trivial space: every vector is zero
    refine ⟨1, one_pos, fun v T hT => ?_⟩
    haveI := hemp
    have hv : complexifyVec v = 0 := by
      have h := jb.basis.sum_repr (complexifyVec v)
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h
      exact h.symm
    have hv0 : v = 0 := complexifyVec_eq_zero_iff.mp hv
    subst hv0
    simp
  · exact ⟨cB jb hne, cB_pos jb hne, h hne⟩

end LinearSystems
