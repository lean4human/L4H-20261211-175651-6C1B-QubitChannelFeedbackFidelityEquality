import FilterMinimum

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace QubitFeedback

/-- At a determinant-one trace minimum attained by the identity, the density is scalar. -/
theorem scalar_of_identity_trace_min {R : QubitMatrix} (hR : R.PosDef)
    (hmin : ∀ C ∈ detOnePositive, R.trace.re ≤ (R * C).trace.re) :
    ∃ r : ℝ, R = (r : ℂ) • (1 : QubitMatrix) := by
  obtain ⟨ht, hd⟩ := trace_det_eigenvalues R hR.isHermitian
  have h₀ := hR.eigenvalues_pos 0
  have h₁ := hR.eigenvalues_pos 1
  have hdetPos : 0 < R.det.re := hd ▸ mul_pos h₀ h₁
  have him : R.det.im = 0 := by simpa using hR.posSemidef.det_nonneg.2.symm
  have hdetReal : (R.det.re : ℂ) = R.det := Complex.ext rfl (by simpa using him.symm)
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (fun h => by
    have hz := congrArg Complex.re h
    exact hdetPos.ne' hz)
  let r := Real.sqrt R.det.re
  have hr : 0 < r := Real.sqrt_pos.2 hdetPos
  have hrSq : r ^ 2 = R.det.re := Real.sq_sqrt hdetPos.le
  let C := (r : ℂ) • R⁻¹
  have hCr : C ∈ detOnePositive := by
    refine ⟨hR.posSemidef.inv.smul (show (0 : ℂ) ≤ (r : ℂ) by exact_mod_cast hr.le), ?_⟩
    have hcsq : (r : ℂ) ^ 2 = R.det := by exact (by exact_mod_cast hrSq : (r : ℂ) ^ 2 = ↑R.det.re).trans hdetReal
    change ((r : ℂ) • R⁻¹).det = 1
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin, hcsq]
    rw [mul_comm]
    exact R.det_nonsing_inv_mul_det hunit
  have hineq := hmin C hCr
  have heval : (R * C).trace.re = 2 * r := by
    simp [C, Matrix.mul_nonsing_inv R hunit, Matrix.trace_one]
    ring
  rw [heval, ht] at hineq
  have hs : 0 ≤ (2 * r - (hR.isHermitian.eigenvalues 0 + hR.isHermitian.eigenvalues 1)) *
      (2 * r + (hR.isHermitian.eigenvalues 0 + hR.isHermitian.eigenvalues 1)) :=
    mul_nonneg (sub_nonneg.mpr hineq) (by positivity)
  have he : hR.isHermitian.eigenvalues 0 = hR.isHermitian.eigenvalues 1 := by
    have hsquare : (hR.isHermitian.eigenvalues 0 - hR.isHermitian.eigenvalues 1) ^ 2 ≤ 0 := by
      nlinarith only [hs, hrSq, hd]
    by_contra h
    exact (not_lt_of_ge hsquare) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  let a := hR.isHermitian.eigenvalues 0
  refine ⟨a, ?_⟩
  have hspec : Matrix.diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) =
      (a : ℂ) • (1 : QubitMatrix) := by
    rw [Matrix.smul_one_eq_diagonal]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact congrArg RCLike.ofReal he.symm
  calc
    R = Unitary.conjStarAlgAut ℂ QubitMatrix hR.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues)) :=
      hR.isHermitian.spectral_theorem
    _ = _ := by rw [hspec, map_smul, map_one]

/-- The first marginal traces out the second qubit. -/
def firstMarginal (ρ : BipartiteMatrix) : QubitMatrix :=
  ∑ k : Fin 2, ρ.submatrix (fun i => (i,k)) (fun j => (j,k))

/-- The second marginal traces out the first qubit. -/
def secondMarginal (ρ : BipartiteMatrix) : QubitMatrix :=
  ∑ k : Fin 2, ρ.submatrix (fun i => (k,i)) (fun j => (k,j))

theorem posDef_firstMarginal {ρ : BipartiteMatrix} (hρ : ρ.PosDef) :
    (firstMarginal ρ).PosDef := by
  rw [firstMarginal, Fin.sum_univ_two]
  exact (hρ.submatrix (fun _ _ h => congrArg Prod.fst h)).add
    (hρ.submatrix (fun _ _ h => congrArg Prod.fst h))

theorem posDef_secondMarginal {ρ : BipartiteMatrix} (hρ : ρ.PosDef) :
    (secondMarginal ρ).PosDef := by
  rw [secondMarginal, Fin.sum_univ_two]
  exact (hρ.submatrix (fun _ _ h => congrArg Prod.snd h)).add
    (hρ.submatrix (fun _ _ h => congrArg Prod.snd h))

theorem trace_mul_kronecker_first (ρ : BipartiteMatrix) (C : QubitMatrix) :
    (ρ * (C ⊗ₖ (1 : QubitMatrix))).trace = (firstMarginal ρ * C).trace := by
  simp only [firstMarginal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem trace_mul_kronecker_second (ρ : BipartiteMatrix) (C : QubitMatrix) :
    (ρ * ((1 : QubitMatrix) ⊗ₖ C)).trace = (secondMarginal ρ * C).trace := by
  simp only [secondMarginal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem sqrt_mul_sqrt_of_mem {A : QubitMatrix} (hA : A ∈ detOnePositive) :
    CFC.sqrt A * CFC.sqrt A = A := by
  simpa only [pow_two] using CFC.sq_sqrt A hA.1.nonneg

theorem sqrt_posDef_of_mem {A : QubitMatrix} (hA : A ∈ detOnePositive) :
    (CFC.sqrt A).PosDef := by
  refine (CFC.sqrt_nonneg A).posSemidef.posDef_iff_det_ne_zero.mpr ?_
  have h := congrArg Matrix.det (sqrt_mul_sqrt_of_mem hA)
  simp only [Matrix.det_mul] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one (h.trans hA.2)

private theorem congruence_mem_detOne {A C : QubitMatrix} (hA : A ∈ detOnePositive)
    (hC : C ∈ detOnePositive) :
    CFC.sqrt A * C * CFC.sqrt A ∈ detOnePositive := by
  have hS := sqrt_posDef_of_mem hA
  have hp := hC.1.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [hS.isHermitian.eq] at hp
  refine ⟨hp, ?_⟩
  calc
    _ = (CFC.sqrt A * CFC.sqrt A).det := by simp only [Matrix.det_mul, hC.2, mul_one]
    _ = A.det := congrArg Matrix.det (sqrt_mul_sqrt_of_mem hA)
    _ = 1 := hA.2

/-- The positive local filters are the square roots of the minimizing factors. -/
noncomputable def filteredState (ρ : BipartiteMatrix) (A B : QubitMatrix) : BipartiteMatrix :=
  let P := CFC.sqrt A ⊗ₖ CFC.sqrt B
  P * ρ * P

theorem filteredState_posDef {ρ : BipartiteMatrix} (hρ : ρ.PosDef)
    {A B : QubitMatrix} (hA : A ∈ detOnePositive) (hB : B ∈ detOnePositive) :
    (filteredState ρ A B).PosDef := by
  let P := CFC.sqrt A ⊗ₖ CFC.sqrt B
  have hP : P.PosDef := (sqrt_posDef_of_mem hA).kronecker (sqrt_posDef_of_mem hB)
  change (P * ρ * P).PosDef
  have hpos := hρ.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hP.isUnit)
  rwa [hP.isHermitian.eq] at hpos

private theorem trace_congruence_mul (P ρ C : BipartiteMatrix) :
    (P * ρ * P * C).trace = (ρ * (P * C * P)).trace := by
  calc
    _ = (P * (ρ * (P * C))).trace := by simp only [mul_assoc]
    _ = ((ρ * (P * C)) * P).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

theorem filterObjective_first_update (ρ : BipartiteMatrix) {A B : QubitMatrix}
    (hB : B ∈ detOnePositive) (C : QubitMatrix) :
    filterObjective ρ (CFC.sqrt A * C * CFC.sqrt A) B =
      (firstMarginal (filteredState ρ A B) * C).trace.re := by
  rw [← trace_mul_kronecker_first]
  unfold filteredState filterObjective
  rw [trace_congruence_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, sqrt_mul_sqrt_of_mem hB]

theorem filterObjective_second_update (ρ : BipartiteMatrix) {A B : QubitMatrix}
    (hA : A ∈ detOnePositive) (C : QubitMatrix) :
    filterObjective ρ A (CFC.sqrt B * C * CFC.sqrt B) =
      (secondMarginal (filteredState ρ A B) * C).trace.re := by
  rw [← trace_mul_kronecker_second]
  unfold filteredState filterObjective
  rw [trace_congruence_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, sqrt_mul_sqrt_of_mem hA]

/-- A full-rank two-qubit state has invertible local filters with scalar marginals. -/
theorem exists_locally_whitened {ρ : BipartiteMatrix} (hρ : ρ.PosDef) :
    ∃ A B : QubitMatrix, A ∈ detOnePositive ∧ B ∈ detOnePositive ∧
      (filteredState ρ A B).PosDef ∧
      ∃ a b : ℝ, firstMarginal (filteredState ρ A B) = (a : ℂ) • (1 : QubitMatrix) ∧
        secondMarginal (filteredState ρ A B) = (b : ℂ) • (1 : QubitMatrix) := by
  obtain ⟨A, B, hA, hB, hmin⟩ := exists_filter_minimizer hρ
  have hfiltered := filteredState_posDef hρ hA hB
  have hminFirst : ∀ C ∈ detOnePositive,
      (firstMarginal (filteredState ρ A B)).trace.re ≤
        (firstMarginal (filteredState ρ A B) * C).trace.re := by
    intro C hC
    have href := filterObjective_first_update ρ (A := A) hB 1
    rw [mul_one, sqrt_mul_sqrt_of_mem hA, mul_one] at href
    rw [← href, ← filterObjective_first_update ρ hB C]
    exact hmin _ (congruence_mem_detOne hA hC) _ hB
  have hminSecond : ∀ C ∈ detOnePositive,
      (secondMarginal (filteredState ρ A B)).trace.re ≤
        (secondMarginal (filteredState ρ A B) * C).trace.re := by
    intro C hC
    have href := filterObjective_second_update ρ (B := B) hA 1
    rw [mul_one, sqrt_mul_sqrt_of_mem hB, mul_one] at href
    rw [← href, ← filterObjective_second_update ρ hA C]
    exact hmin _ hA _ (congruence_mem_detOne hB hC)
  obtain ⟨a, ha⟩ := scalar_of_identity_trace_min (posDef_firstMarginal hfiltered) hminFirst
  obtain ⟨b, hb⟩ := scalar_of_identity_trace_min (posDef_secondMarginal hfiltered) hminSecond
  exact ⟨A, B, hA, hB, hfiltered, a, b, ha, hb⟩

end QubitFeedback
