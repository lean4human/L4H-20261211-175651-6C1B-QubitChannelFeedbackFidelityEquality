import Covariance

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SixC1BCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem splitter_exists_eigenvector [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (J : Matrix ι ι ℝ) :
    ∃ (eigenvalue : ℝ) (v : ι → ℝ), v ≠ 0 ∧ splitter G J *ᵥ v = eigenvalue • v := by
  classical
  let H := averaged G J
  let D := difference G J
  let R := CFC.sqrt H
  let W := R⁻¹ * D * R⁻¹
  have hH : H.PosDef := averaged_posDef hG J
  have hD : D.IsHermitian := difference_isHermitian hG.isHermitian J
  have hR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hRs : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hRdet : IsUnit R.det := by
    have hHdet := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    rw [← hR, Matrix.det_mul] at hHdet
    exact isUnit_iff_ne_zero.mpr (fun hzero => isUnit_iff_ne_zero.mp hHdet
      (by simp [hzero]))
  have hRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRdet
  have hW : W.IsHermitian := by
    change Wᴴ = W
    unfold W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRs.inv.eq, hD.eq,
      Matrix.mul_assoc]
  let i : ι := Classical.choice inferInstance
  let u := (hW.eigenvectorBasis i).ofLp
  have hu : u ≠ 0 := fun hz => hW.eigenvectorBasis.orthonormal.ne_zero i
    ((WithLp.ofLp_eq_zero _).mp hz)
  let v := R⁻¹ *ᵥ u
  have hRv : R *ᵥ v = u := by
    unfold v
    rw [Matrix.mulVec_mulVec, hRi, Matrix.one_mulVec]
  have hv : v ≠ 0 := fun hz => hu (by simpa only [hz, Matrix.mulVec_zero] using hRv.symm)
  have hRS : R * splitter G J = R⁻¹ * D := by
    change R * splitter G J = R⁻¹ * difference G J
    rw [← averaged_mul_splitter hG J]
    change R * splitter G J = R⁻¹ * (H * splitter G J)
    rw [← hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hiR, Matrix.one_mul]
  have hWR : W * R = R⁻¹ * D := by
    unfold W
    rw [Matrix.mul_assoc (R⁻¹ * D), hiR, Matrix.mul_one]
  refine ⟨hW.eigenvalues i, v, hv, ?_⟩
  have he : R *ᵥ (splitter G J *ᵥ v) = R *ᵥ (hW.eigenvalues i • v) := by
    rw [Matrix.mulVec_mulVec, hRS, ← hWR, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, hRv]
    exact hW.mulVec_eigenvectorBasis i
  have he' := congrArg (fun x : ι → ℝ => R⁻¹ *ᵥ x) he
  change R⁻¹ *ᵥ (R *ᵥ (splitter G J *ᵥ v)) =
    R⁻¹ *ᵥ (R *ᵥ (hW.eigenvalues i • v)) at he'
  rw [Matrix.mulVec_mulVec _ R⁻¹ R, Matrix.mulVec_mulVec _ R⁻¹ R, hiR,
    Matrix.one_mulVec, Matrix.one_mulVec] at he'
  exact he'

end SixC1BCovariance
