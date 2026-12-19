import Planes

open Matrix

namespace SixC1BCovariance

/-- In paired coordinates, the complex structure rotates each pair. -/
noncomputable def standardComplexStructure : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private theorem congruence_apply {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ)
    (M : Matrix ι ι ℝ) (i j : κ) :
    (Pᵀ * M * P) i j = pairing M (P.col i) (P.col j) := by
  rw [Matrix.mul_assoc]
  rfl

/-- A change of real coordinates gives two orthogonal two-dimensional covariance blocks,
and preserves the complex structure in the corresponding paired coordinates. -/
theorem exists_covariance_block_basis {G J : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : G.PosDef) (hJ : J * J = -1) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
      J * P = P * standardComplexStructure ∧
      ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → (Pᵀ * G * P) i j = 0 := by
  classical
  let H := averaged G J
  obtain ⟨eigenvalue, v, hv, hvEig⟩ := splitter_exists_eigenvector hG J
  obtain ⟨w, hw, hvw, hJvw⟩ := exists_orthogonal_to_two (ι := Fin 4) (by decide)
    H v (J *ᵥ v)
  obtain ⟨hvJw, hJvJw⟩ := orthogonal_pair_J_invariant hJ hvw hJvw
  change pairing H v (J *ᵥ w) = 0 at hvJw
  change pairing H (J *ᵥ v) (J *ᵥ w) = 0 at hJvJw
  have hvJv : pairing H v (J *ᵥ v) = 0 := pairing_averaged_self_J hG hJ v
  have hwJw : pairing H w (J *ᵥ w) = 0 := pairing_averaged_self_J hG hJ w
  have hH := (averaged_posDef hG J).isHermitian
  have hJvv : pairing H (J *ᵥ v) v = 0 := (pairing_symm hH _ _).trans hvJv
  have hJww : pairing H (J *ᵥ w) w = 0 := (pairing_symm hH _ _).trans hwJw
  have hwv : pairing H w v = 0 := (pairing_symm hH _ _).trans hvw
  have hwJv : pairing H w (J *ᵥ v) = 0 := (pairing_symm hH _ _).trans hJvw
  have hJwv : pairing H (J *ᵥ w) v = 0 := (pairing_symm hH _ _).trans hvJw
  have hJwJv : pairing H (J *ᵥ w) (J *ᵥ v) = 0 := (pairing_symm hH _ _).trans hJvJw
  let columns : Fin 4 → Fin 4 → ℝ := ![v, J *ᵥ v, w, J *ᵥ w]
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j => columns j i)
  have hcolumn (i : Fin 4) : P.col i = columns i := rfl
  have hdiag : Pᵀ * H * P = diagonal (fun i => pairing H (columns i) (columns i)) := by
    ext i j
    rw [congruence_apply, hcolumn, hcolumn, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [columns, hvJv, hwJw, hvw, hJvw, hvJw, hJvJw, hJvv, hJww, hwv, hwJv, hJwv, hJwJv]
  have hcol_ne (i : Fin 4) : columns i ≠ 0 := by
    fin_cases i <;> simp [columns, hv, hw, complexStructure_apply_ne_zero hJ hv,
      complexStructure_apply_ne_zero hJ hw]
  have hdiag_det : (Pᵀ * H * P).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr
      (fun i _ => (pairing_pos (averaged_posDef hG J) (hcol_ne i)).ne')
  have hPdet : P.det ≠ 0 := fun he => hdiag_det (by simp [Matrix.det_mul, he])
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hPdet), ?_, ?_⟩
  · ext i j
    change (J *ᵥ columns j) i = (P * standardComplexStructure) i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j <;>
      simp [standardComplexStructure, P, columns, complexStructure_sq_apply hJ]
  · have hJvEig := splitter_apply_J hG hJ hvEig
    have gvw := pairing_original_zero_of_eigenvector hG hvEig hvw
    have gvJw := pairing_original_zero_of_eigenvector hG hvEig hvJw
    have gJvw := pairing_original_zero_of_eigenvector hG hJvEig hJvw
    have gJvJw := pairing_original_zero_of_eigenvector hG hJvEig hJvJw
    have gwv := (pairing_symm hG.isHermitian w v).trans gvw
    have gJwv := (pairing_symm hG.isHermitian (J *ᵥ w) v).trans gvJw
    have gwJv := (pairing_symm hG.isHermitian w (J *ᵥ v)).trans gJvw
    have gJwJv := (pairing_symm hG.isHermitian (J *ᵥ w) (J *ᵥ v)).trans gJvJw
    intro i j hij
    rw [congruence_apply, hcolumn, hcolumn]
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; exact hij (by decide)) |
        simp [columns, gvw, gvJw, gJvw, gJvJw, gwv, gJwv, gwJv, gJwJv]

end SixC1BCovariance
