import DeterminantOptimal
import QuaternionRays

open Matrix

namespace SixC1B

abbrev magic := SixC1BQuaternion.QComplex

noncomputable def magicCoefficient (i : Fin 4) : M :=
  ![!![1 / 2, 0; 0, 1 / 2],
    !![0, -Complex.I / 2; -Complex.I / 2, 0],
    !![0, 1 / 2; -1 / 2, 0],
    !![-Complex.I / 2, 0; 0, Complex.I / 2]] i

noncomputable def magicCoords (A : M) : Fin 4 → ℂ := fun i => coordinate (magicCoefficient i) A

theorem magic_det (z : Fin 4 → ℂ) : (magic z).det = ∑ i, z i ^ 2 :=
  SixC1BQuaternion.det_QComplex z

theorem magic_coords_magic (z : Fin 4 → ℂ) : magicCoords (magic z) = z := by
  funext i
  fin_cases i <;> simp [magicCoords, coordinate, magicCoefficient, SixC1BQuaternion.QComplex,
    Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp

theorem magic_magic_coords (A : M) : magic (magicCoords A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicCoords, coordinate, magicCoefficient, SixC1BQuaternion.QComplex, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp
  all_goals ring

private theorem coordinate_sandwich (W L R A : M) :
    coordinate W (L * A * R) = coordinate (Lᵀ * W * Rᵀ) A := by
  simp only [coordinate, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

theorem filtered_determinant_optimal {size₁ size₂ : ℕ}
    (L R : M) (hL : IsUnit L.det) (hR : IsUnit R.det)
    (z : Fin size₁ → Fin 4 → ℝ) (other : Fin size₂ → M)
    (h : ∀ X : M, (∑ a, (L * magic (fun i => (z a i : ℂ)) * R) * X *
        (L * magic (fun i => (z a i : ℂ)) * R)ᴴ) = ∑ b, other b * X * (other b)ᴴ) :
    determinantScore other ≤ determinantScore (fun a => L * magic (fun i => (z a i : ℂ)) * R) := by
  let coeff := fun i => (L⁻¹)ᵀ * magicCoefficient i * (R⁻¹)ᵀ
  exact determinant_optimal_of_real_coordinates _ other h coeff (L.det * R.det)
    (fun K => by
      have he : L * (L⁻¹ * K * R⁻¹) * R = K := by
        rw [← Matrix.mul_assoc L (L⁻¹ * K) R⁻¹, Matrix.mul_nonsing_inv_cancel_left L _ hL,
          Matrix.nonsing_inv_mul_cancel_right R K hR]
      have hK := congrArg Matrix.det he
      rw [Matrix.det_mul, Matrix.det_mul] at hK
      conv_lhs => rw [← hK]
      simp only [coeff, ← coordinate_sandwich]
      change L.det * (L⁻¹ * K * R⁻¹).det * R.det =
        L.det * R.det * ∑ i, (magicCoords (L⁻¹ * K * R⁻¹) i)^2
      rw [← magic_det, magic_magic_coords]
      ring)
    (fun a i => by
      simp only [coeff, ← coordinate_sandwich]
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left L _ hL,
        Matrix.mul_nonsing_inv_cancel_right R _ hR]
      change ((magicCoords (magic (fun j => (z a j : ℂ)))) i).im = 0
      rw [magic_coords_magic]
      simp)

end SixC1B
