import MagicBasis
import PlaneFactor
import Choose

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixC1B

open SixC1BQuaternion (Q QLinear)

def covariance {size : ℕ} (q : Fin size → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∑ a, q a i * q a j

theorem covariance_sqrt_cols (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosSemidef) :
    covariance (CFC.sqrt C).col = C := by
  have hHermitian := (CFC.sqrt_nonneg C).posSemidef.isHermitian
  have hMul : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  calc
    _ = CFC.sqrt C * (CFC.sqrt C)ᴴ := by
      ext i j
      simp [covariance, Matrix.mul_apply]
    _ = C := by rw [hHermitian.eq, hMul]

private theorem filtered_linear_expansion (L R : M) (q : Fin 4 → ℝ) :
    L * Q q * R = ∑ i, q i • (L * Q (Pi.single i 1) * R) := by
  have hq : (∑ i : Fin 4, q i • Pi.single i (1 : ℝ)) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Pi.smul_apply]
  have hQ : Q q = ∑ i, q i • Q (Pi.single i 1) := by
    change QLinear q = ∑ i, q i • QLinear (Pi.single i 1)
    calc
      QLinear q = QLinear (∑ i : Fin 4, q i • Pi.single i (1 : ℝ)) :=
        congrArg QLinear hq.symm
      _ = _ := by
        rw [map_sum]
        simp_rw [map_smul]
  rw [hQ, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul]

theorem filtered_channel_covariance {size : ℕ} (q : Fin size → Fin 4 → ℝ) (L R X : M) :
    (∑ a, (L * Q (q a) * R) * X * (L * Q (q a) * R)ᴴ) =
      ∑ i, ∑ j, covariance q i j •
        ((L * Q (Pi.single i 1) * R) * X * (L * Q (Pi.single j 1) * R)ᴴ) := by
  simp_rw [filtered_linear_expansion L R (q _), conjTranspose_sum, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, covariance, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]

theorem optimal_of_filtered_covariance
    (channel : M →ₗ[ℂ] M) {size : ℕ} (L R : M)
    (hL : IsUnit L.det) (hR : IsUnit R.det)
    (q : Fin size → Fin 4 → ℝ) (hC : (covariance q).PosDef)
    (hrep : Represents channel (fun a => L * Q (q a) * R)) :
    ∃ K : Fin 4 → M, Represents channel K ∧
      (∀ otherSize (other : Fin otherSize → M), Represents channel other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b)) := by
  classical
  obtain ⟨u, upure, uunit, ucomm⟩ := SixC1BQuaternion.exists_unit_pure_commute_gram L
  obtain ⟨P, v, w, A, B, hP, hplane⟩ :=
    SixC1BCovariance.exists_covariance_plane_factor hC (SixC1BQuaternion.leftMul_sq upure uunit)
  let r := P.col
  let K (a : Fin 4) := L * Q (r a) * R
  have hcr : covariance r = covariance q := by
    rw [← hP]
    ext i j
    simp [covariance, r, Matrix.mul_apply]
  have hchan (X : M) : (∑ a, K a * X * (K a)ᴴ) = channel X :=
    calc
      _ = ∑ a, (L * Q (q a) * R) * X * (L * Q (q a) * R)ᴴ := by
        rw [show (∑ a, K a * X * (K a)ᴴ) =
          ∑ a, (L * Q (r a) * R) * X * (L * Q (r a) * R)ᴴ by rfl,
          filtered_channel_covariance r, filtered_channel_covariance q, hcr]
      _ = _ := hrep.2 X
  have htp : ∑ a, (K a)ᴴ * K a = 1 := by
    apply Matrix.ext
    intro i j
    have he := congrArg Matrix.trace (hchan (Matrix.single j i (1 : ℂ)))
    rw [← hrep.2] at he
    simp only [Matrix.trace_sum] at he
    have hpair (W : M) :
        (W * Matrix.single j i (1 : ℂ) * Wᴴ).trace = (Wᴴ * W) i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
    simp only [hpair, ← Matrix.sum_apply, hrep.1] at he
    exact he
  refine ⟨K, ⟨htp, hchan⟩, ?_, ?_⟩
  · intro otherSize other hother
    exact filtered_determinant_optimal L R hL hR r other (fun X => (hchan X).trans (hother.2 X).symm)
  · refine SixC1BQuaternion.filtered_abs_commute_of_two_planes L R upure uunit ucomm
      r v w ?_ htp
    intro a
    fin_cases a
    · exact Or.inl ⟨A 0 0, A 1 0, (hplane 0).1⟩
    · exact Or.inl ⟨A 0 1, A 1 1, (hplane 1).1⟩
    · exact Or.inr ⟨B 0 0, B 1 0, (hplane 0).2⟩
    · exact Or.inr ⟨B 0 1, B 1 1, (hplane 1).2⟩

end SixC1B
