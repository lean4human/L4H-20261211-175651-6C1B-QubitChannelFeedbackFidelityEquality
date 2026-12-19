import Mathlib

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixC1B

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

theorem norm_det_abs (A : QubitMatrix) : ‖(CFC.abs A).det‖ = ‖A.det‖ := by
  have he : (CFC.abs A).det * (CFC.abs A).det = star A.det * A.det := by
    have h := congrArg Matrix.det (CFC.abs_mul_abs A)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose]
      using h
  have hs := congrArg norm he
  simp only [norm_mul, norm_star] at hs
  nlinarith [norm_nonneg (CFC.abs A).det, norm_nonneg A.det]

theorem hermitian_trace_identity (A : QubitMatrix) (hA : A.PosSemidef) :
    Complex.normSq A.trace = (Aᴴ * A).trace.re + 2 * ‖A.det‖ := by
  have hI : A.trace ^ 2 = (A * A).trace + 2 * A.det := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two]
    ring
  have htrace := Complex.nonneg_iff.mp hA.trace_nonneg
  have hdet : 0 ≤ A.det := hA.det_nonneg
  have hdet' := Complex.nonneg_iff.mp hdet
  have hd : ‖A.det‖ = A.det.re := by
    calc
      ‖A.det‖ = ‖(A.det.re : ℂ)‖ := by
        congr 1
        apply Complex.ext <;> simp [← hdet'.2]
      _ = _ := by simp [abs_of_nonneg hdet'.1]
  rw [hA.isHermitian.eq, hd]
  have hr := congrArg Complex.re hI
  norm_num [pow_two, Complex.mul_re, Complex.add_re, ← htrace.2, ← hdet'.2] at hr
  simpa [Complex.normSq_apply, ← htrace.2] using hr

theorem trace_bound (A : QubitMatrix) :
    Complex.normSq A.trace ≤ (Aᴴ * A).trace.re + 2 * ‖A.det‖ := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hd : A.det = a*d-b*c := Matrix.det_fin_two A
  have htri : ‖a*d‖ ≤ ‖A.det‖ + ‖b‖*‖c‖ := by
    simpa only [hd, sub_add_cancel, norm_mul] using norm_add_le (A.det) (b*c)
  have hreal : (star a * d).re ≤ ‖a*d‖ := by
    simpa only [norm_mul, norm_star] using Complex.re_le_norm (star a * d)
  have hnorm (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have htr : Complex.normSq A.trace =
      ‖a‖ ^ 2 + ‖d‖ ^ 2 + 2 * (star a * d).re := by
    change Complex.normSq (∑ i : Fin 2, A i i) = _
    rw [Fin.sum_univ_two]
    change Complex.normSq (a + d) = _
    simp only [← hnorm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hgram : (Aᴴ * A).trace.re = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    simp only [← hnorm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, a, b, c, d]
    ring
  rw [htr, hgram]
  nlinarith [sq_nonneg (‖b‖ - ‖c‖)]

end SixC1B
