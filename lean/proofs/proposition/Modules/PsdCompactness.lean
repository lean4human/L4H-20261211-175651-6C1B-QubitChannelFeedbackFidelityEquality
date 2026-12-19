import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Matrix

namespace SixC1BCompact

/-- The real part of the trace is a continuous linear statistic. -/
theorem continuous_traceReal {ι : Type*} [Fintype ι] :
    Continuous (fun A : Matrix ι ι ℂ => A.trace.re) := by
  unfold Matrix.trace
  fun_prop

theorem traceReal_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hA.diag_nonneg.1

open scoped Matrix.Norms.L2Operator in
theorem norm_le_traceReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  classical
  have htrace : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  conv_lhs =>
    rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (traceReal_nonneg hA)).mpr
  intro i
  rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (hA.eigenvalues_nonneg i), htrace]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

open scoped Matrix.Norms.L2Operator in
theorem isCompact_psd_traceReal_le {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ℝ) :
    IsCompact {A : Matrix ι ι ℂ | A.PosSemidef ∧ A.trace.re ≤ C} := by
  have hClosed : IsClosed {A : Matrix ι ι ℂ | A.PosSemidef ∧ A.trace.re ≤ C} :=
    Matrix.posSemidef_is_closed.inter (isClosed_le continuous_traceReal continuous_const)
  refine (isCompact_closedBall (0 : Matrix ι ι ℂ) C).of_isClosed_subset hClosed ?_
  intro A hA
  exact mem_closedBall_zero_iff.mpr ((norm_le_traceReal hA.1).trans hA.2)

end SixC1BCompact
