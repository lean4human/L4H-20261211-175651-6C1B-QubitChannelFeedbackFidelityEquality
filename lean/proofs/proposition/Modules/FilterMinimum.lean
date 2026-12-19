import PsdCompactness

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace QubitFeedback

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev BipartiteMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def detOnePositive : Set QubitMatrix :=
  {A | A.PosSemidef ∧ A.det = 1}

def filterObjective (ρ : BipartiteMatrix) (A B : QubitMatrix) : ℝ :=
  (ρ * (A ⊗ₖ B)).trace.re

theorem posDef_of_mem_detOnePositive {A : QubitMatrix} (hA : A ∈ detOnePositive) :
    A.PosDef :=
  hA.1.posDef_iff_det_ne_zero.mpr (hA.2.trans_ne one_ne_zero)

private theorem trace_real_psd {ι : Type*} [Fintype ι] {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : X.trace = (X.trace.re : ℂ) := by
  have h := hX.trace_nonneg
  exact Complex.ext rfl (by simpa using h.2.symm)

theorem trace_det_eigenvalues (A : QubitMatrix) (hA : A.IsHermitian) :
    A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 ∧
      A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
  constructor
  · simp [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  · have hd := congrArg (fun z : ℂ => RCLike.re z) hA.det_eq_prod_eigenvalues
    calc
      A.det.re = RCLike.re A.det := by rw [RCLike.re_eq_complex_re]
      _ = _ := by simpa only [Fin.prod_univ_two, ← RCLike.ofReal_mul, RCLike.ofReal_re] using hd

private theorem trace_ge_two {A : QubitMatrix} (hA : A ∈ detOnePositive) :
    2 ≤ A.trace.re := by
  obtain ⟨ht, hd⟩ := trace_det_eigenvalues A hA.1.isHermitian
  have hd' : 1 = hA.1.isHermitian.eigenvalues 0 * hA.1.isHermitian.eigenvalues 1 := by
    calc
      1 = A.det.re := by simp only [hA.2, Complex.one_re]
      _ = _ := hd
  rw [ht]
  nlinarith [hA.1.eigenvalues_nonneg 0, hA.1.eigenvalues_nonneg 1,
    sq_nonneg (hA.1.isHermitian.eigenvalues 0 - hA.1.isHermitian.eigenvalues 1)]

theorem trace_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [hC, star_eq_conjTranspose, Matrix.trace_mul_cycle']
  exact SixC1BCompact.traceReal_nonneg (by simpa only [mul_assoc] using hX.mul_mul_conjTranspose_same C)

/-- A positive lower spectral bound controls the traces of both filter factors. -/
theorem filterObjective_ge (ρ : BipartiteMatrix) {m : ℝ}
    (hρ : ((m : ℂ) • (1 : BipartiteMatrix)) ≤ ρ)
    {A B : QubitMatrix} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    m * A.trace.re * B.trace.re ≤ filterObjective ρ A B := by
  have h := trace_mul_re_nonneg (Matrix.le_iff.mp hρ) (hA.kronecker hB)
  rw [sub_mul, Matrix.trace_sub, Complex.sub_re, smul_mul_assoc, one_mul,
    Matrix.trace_smul, Matrix.trace_kronecker, trace_real_psd hA, trace_real_psd hB] at h
  simpa [filterObjective, ← Complex.ofReal_mul, mul_assoc] using sub_nonneg.mp h

private theorem continuous_objective (ρ : BipartiteMatrix) :
    Continuous (fun p : QubitMatrix × QubitMatrix => filterObjective ρ p.1 p.2) := by
  simp only [filterObjective, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply]
  fun_prop

/-- Positive definiteness provides a uniform positive lower bound for the objective. -/
theorem exists_strict_lower_bound {ρ : BipartiteMatrix} (hρ : ρ.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ((m : ℂ) • (1 : BipartiteMatrix)) ≤ ρ := by
  obtain ⟨m, hm, hbound⟩ :=
    (CFC.exists_pos_algebraMap_le_iff ρ).mpr (fun x hx => hρ.isStrictlyPositive.spectrum_pos hx)
  exact ⟨m, hm, by simpa [Algebra.algebraMap_eq_smul_one] using hbound⟩

private def filterSublevel (ρ : BipartiteMatrix) (reference : ℝ) :
    Set (QubitMatrix × QubitMatrix) :=
  {p | p.1 ∈ detOnePositive ∧ p.2 ∈ detOnePositive ∧ filterObjective ρ p.1 p.2 ≤ reference}

private theorem isClosed_filterSublevel (ρ : BipartiteMatrix) (reference : ℝ) :
    IsClosed (filterSublevel ρ reference) := by
  have hdetCont : Continuous (Matrix.det : QubitMatrix → ℂ) := by
    change Continuous (fun M : QubitMatrix => M.det)
    simp only [Matrix.det_fin_two]
    fun_prop
  have hdetClosed : IsClosed detOnePositive :=
    Matrix.posSemidef_is_closed.inter (isClosed_eq hdetCont continuous_const)
  exact (hdetClosed.preimage continuous_fst).inter
    ((hdetClosed.preimage continuous_snd).inter (isClosed_le (continuous_objective ρ) continuous_const))

private theorem isCompact_filterSublevel {ρ : BipartiteMatrix} {m : ℝ} (hm : 0 < m)
    (hbound : ((m : ℂ) • (1 : BipartiteMatrix)) ≤ ρ) (reference : ℝ) :
    IsCompact (filterSublevel ρ reference) := by
  let cap := reference / (2 * m)
  let bounded : Set QubitMatrix := {X | X.PosSemidef ∧ X.trace.re ≤ cap}
  have hsubset : filterSublevel ρ reference ⊆ bounded ×ˢ bounded := by
    intro p hp
    have h₀ : m * p.1.trace.re * p.2.trace.re ≤ reference :=
      (filterObjective_ge ρ hbound hp.1.1 hp.2.1.1).trans hp.2.2
    have h₁ := trace_ge_two hp.1
    have h₂ := trace_ge_two hp.2.1
    refine ⟨⟨hp.1.1, (le_div_iff₀ (by positivity : 0 < 2 * m)).mpr ?_⟩,
      ⟨hp.2.1.1, (le_div_iff₀ (by positivity : 0 < 2 * m)).mpr ?_⟩⟩
    · calc
        p.1.trace.re * (2 * m) = m * p.1.trace.re * 2 := by ring
        _ ≤ m * p.1.trace.re * p.2.trace.re :=
          mul_le_mul_of_nonneg_left h₂ (mul_nonneg hm.le (by linarith only [h₁]))
        _ ≤ reference := h₀
    · calc
        p.2.trace.re * (2 * m) = m * 2 * p.2.trace.re := by ring
        _ ≤ m * p.1.trace.re * p.2.trace.re :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hm.le) (by linarith only [h₂])
        _ ≤ reference := h₀
  have hcompactBox : IsCompact bounded := SixC1BCompact.isCompact_psd_traceReal_le cap
  exact (hcompactBox.prod hcompactBox).of_isClosed_subset (isClosed_filterSublevel ρ reference) hsubset

/-- The positive determinant-one product filter objective attains its global minimum. -/
theorem exists_filter_minimizer {ρ : BipartiteMatrix} (hρ : ρ.PosDef) :
    ∃ A B : QubitMatrix, A ∈ detOnePositive ∧ B ∈ detOnePositive ∧
      ∀ A' ∈ detOnePositive, ∀ B' ∈ detOnePositive,
        filterObjective ρ A B ≤ filterObjective ρ A' B' := by
  obtain ⟨m, hm, hbound⟩ := exists_strict_lower_bound hρ
  let reference := filterObjective ρ 1 1
  have hcompact := isCompact_filterSublevel hm hbound reference
  have hone : (1 : QubitMatrix) ∈ detOnePositive := ⟨Matrix.PosSemidef.one, Matrix.det_one⟩
  have href : (1, 1) ∈ filterSublevel ρ reference := ⟨hone, hone, le_rfl⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨(1, 1), href⟩
    (continuous_objective ρ).continuousOn
  refine ⟨p.1, p.2, hp.1, hp.2.1, fun A' hA' B' hB' => ?_⟩
  by_cases h : filterObjective ρ A' B' ≤ reference
  · have hc : (A', B') ∈ filterSublevel ρ reference := ⟨hA', hB', h⟩
    exact (isMinOn_iff.mp hmin) (A', B') hc
  · exact hp.2.2.trans (le_of_not_ge h)

end QubitFeedback
