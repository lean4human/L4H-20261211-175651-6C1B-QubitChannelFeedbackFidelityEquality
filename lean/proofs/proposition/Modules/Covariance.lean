import Mathlib

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace SixC1BCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def averaged (G J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  G + Jᵀ * G * J

noncomputable def difference (G J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  G - Jᵀ * G * J

noncomputable def splitter (G J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (averaged G J)⁻¹ * difference G J

omit [DecidableEq ι] in
theorem averaged_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) (J : Matrix ι ι ℝ) :
    (averaged G J).PosDef := by
  apply hG.add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hG.posSemidef.conjTranspose_mul_mul_same J

omit [DecidableEq ι] in
theorem difference_isHermitian {G : Matrix ι ι ℝ} (hG : G.IsHermitian)
    (J : Matrix ι ι ℝ) : (difference G J).IsHermitian := by
  unfold difference
  apply hG.sub
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    Matrix.isHermitian_conjTranspose_mul_mul J hG

theorem averaged_mul_splitter {G : Matrix ι ι ℝ} (hG : G.PosDef) (J : Matrix ι ι ℝ) :
    averaged G J * splitter G J = difference G J := by
  unfold splitter
  exact Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (averaged_posDef hG J).isUnit)

theorem transpose_splitter_mul_averaged {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (J : Matrix ι ι ℝ) :
    (splitter G J)ᵀ * averaged G J = difference G J := by
  have h := congrArg Matrix.transpose (averaged_mul_splitter hG J)
  simpa only [Matrix.transpose_mul, (averaged_posDef hG J).isHermitian.isSymm.eq,
    (difference_isHermitian hG.isHermitian J).isSymm.eq] using h

private theorem transpose_sq {J : Matrix ι ι ℝ} (hJ : J * J = -1) :
    Jᵀ * Jᵀ = -1 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_one] using
    congrArg Matrix.transpose hJ

private theorem twice_congruence (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) :
    Jᵀ * (Jᵀ * G * J) * J = G := by
  calc
    _ = (Jᵀ * Jᵀ) * G * (J * J) := by noncomm_ring
    _ = G := by simp [transpose_sq hJ, hJ]

theorem averaged_congruence (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) : Jᵀ * averaged G J * J = averaged G J := by
  unfold averaged
  rw [Matrix.mul_add, Matrix.add_mul, twice_congruence G hJ, add_comm]

theorem difference_congruence (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) : Jᵀ * difference G J * J = -difference G J := by
  unfold difference
  rw [Matrix.mul_sub, Matrix.sub_mul, twice_congruence G hJ, neg_sub]

theorem transpose_mul_averaged (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) : Jᵀ * averaged G J = -(averaged G J * J) := by
  have h := congrArg (fun A : Matrix ι ι ℝ => A * J) (averaged_congruence G hJ)
  have hleft : Jᵀ * averaged G J * J * J = -(Jᵀ * averaged G J) := by
    rw [Matrix.mul_assoc (Jᵀ * averaged G J), hJ]
    simp
  change Jᵀ * averaged G J * J * J = averaged G J * J at h
  rw [hleft] at h
  exact neg_eq_iff_eq_neg.mp h

theorem transpose_mul_difference (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) : Jᵀ * difference G J = difference G J * J := by
  have h := congrArg (fun A : Matrix ι ι ℝ => A * J) (difference_congruence G hJ)
  change Jᵀ * difference G J * J * J = -difference G J * J at h
  rw [Matrix.mul_assoc (Jᵀ * difference G J), hJ] at h
  simpa only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_inj] using h

theorem splitter_anticommutes {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) : splitter G J * J = -(J * splitter G J) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (averaged_posDef hG J).isUnit
  have h : averaged G J * (splitter G J * J) =
      averaged G J * -(J * splitter G J) := by
    calc
      _ = difference G J * J := by rw [← Matrix.mul_assoc, averaged_mul_splitter hG]
      _ = Jᵀ * difference G J := (transpose_mul_difference G hJ).symm
      _ = (Jᵀ * averaged G J) * splitter G J := by
        rw [Matrix.mul_assoc, averaged_mul_splitter hG]
      _ = _ := by rw [transpose_mul_averaged G hJ]; simp [Matrix.mul_assoc]
  have hp := congrArg (fun A : Matrix ι ι ℝ => (averaged G J)⁻¹ * A) h
  change (averaged G J)⁻¹ * (averaged G J * (splitter G J * J)) =
    (averaged G J)⁻¹ * (averaged G J * -(J * splitter G J)) at hp
  rw [← Matrix.mul_assoc (averaged G J)⁻¹, ← Matrix.mul_assoc (averaged G J)⁻¹,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.one_mul] at hp
  exact hp

end SixC1BCovariance
