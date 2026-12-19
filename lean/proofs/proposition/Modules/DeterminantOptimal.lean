import KrausCoordinates

open Matrix

namespace SixC1B

private theorem norm_quad_le (z : Fin 4 → ℂ) :
    ‖∑ i, z i ^ 2‖ ≤ ∑ i, Complex.normSq (z i) := by
  refine (norm_sum_le Finset.univ (fun i => z i ^ 2)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, norm_mul, ← pow_two, Complex.sq_norm]

private theorem norm_quad_eq_of_real (z : Fin 4 → ℂ) (hz : ∀ i, (z i).im = 0) :
    ‖∑ i, z i ^ 2‖ = ∑ i, Complex.normSq (z i) := by
  have hr (i : Fin 4) : z i = ((z i).re : ℂ) :=
    Complex.ext rfl (by simp [hz i])
  have hs : (∑ i : Fin 4, z i ^ 2) = ((∑ i : Fin 4, (z i).re ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [← hr]
  rw [hs, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Complex.normSq_apply, hz, zero_mul, add_zero, pow_two]

theorem determinant_optimal_of_real_coordinates {size₁ size₂ : ℕ}
    (candidate : Fin size₁ → M) (competitor : Fin size₂ → M)
    (h : ∀ X : M, (∑ a, candidate a * X * (candidate a)ᴴ) =
      ∑ b, competitor b * X * (competitor b)ᴴ)
    (weights : Fin 4 → M) (factor : ℂ)
    (hdet : ∀ K : M, K.det = factor * ∑ i, (coordinate (weights i) K) ^ 2)
    (hreal : ∀ a i, (coordinate (weights i) (candidate a)).im = 0) :
    determinantScore competitor ≤ determinantScore candidate := by
  unfold determinantScore
  calc
    (∑ a, ‖(competitor a).det‖) ≤
        ∑ a, ‖factor‖ * ∑ i, Complex.normSq (coordinate (weights i) (competitor a)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [hdet, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_quad_le _) (norm_nonneg _)
    _ = ∑ a, ‖factor‖ * ∑ i, Complex.normSq (coordinate (weights i) (candidate a)) := by
      simp only [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm (f := fun a i => Complex.normSq (coordinate (weights i) (competitor a))),
        Finset.sum_comm (f := fun a i => Complex.normSq (coordinate (weights i) (candidate a)))]
      exact Finset.sum_congr rfl (fun i _ =>
        (determinant_coordinate_energy_eq candidate competitor h (weights i)).symm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hdet, norm_mul, norm_quad_eq_of_real _ (hreal a)]

end SixC1B
