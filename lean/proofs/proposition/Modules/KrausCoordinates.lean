import Schedules

open Matrix

namespace SixC1B

/-- The quadratic form of the Choi matrix on any coefficient array. -/
def coordinate (weights : M) (A : M) : ℂ :=
  ∑ i, ∑ j, weights i j * A i j

private theorem channel_entry (A : M) (i j k l : Fin 2) :
    (A * Matrix.single j l (1 : ℂ) * Aᴴ) i k = A i j * star (A k l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two]

theorem gram_entries_eq {size₁ size₂ : ℕ}
    (A : Fin size₁ → M) (B : Fin size₂ → M)
    (h : ∀ X : M, (∑ a, A a * X * (A a)ᴴ) = ∑ b, B b * X * (B b)ᴴ)
    (i j k l : Fin 2) :
    (∑ a, A a i j * star (A a k l)) = ∑ b, B b i j * star (B b k l) := by
  have he := congrArg (fun S : M => S i k) (h (Matrix.single j l 1))
  simpa only [Matrix.sum_apply, channel_entry] using he

private theorem normSq_coordinate (W A : M) :
    (Complex.normSq (coordinate W A) : ℂ) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        W i j * star (W k l) * (A i j * star (A k l)) := by
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  simp only [coordinate, ← Complex.star_def]
  rw [← starRingEnd_apply, map_sum]
  simp_rw [map_sum, map_mul, starRingEnd_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

private theorem summed_coordinate {size : ℕ} (A : Fin size → M) (W : M) :
    (∑ a, (Complex.normSq (coordinate W (A a)) : ℂ)) =
      ∑ i, ∑ j, ∑ k, ∑ l, W i j * star (W k l) *
        (∑ a, A a i j * star (A a k l)) := by
  simp_rw [normSq_coordinate, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Finset.sum_comm]

theorem determinant_coordinate_energy_eq {size₁ size₂ : ℕ}
    (A : Fin size₁ → M) (B : Fin size₂ → M)
    (h : ∀ X : M, (∑ a, A a * X * (A a)ᴴ) = ∑ b, B b * X * (B b)ᴴ)
    (W : M) :
    (∑ a, Complex.normSq (coordinate W (A a))) =
      ∑ b, Complex.normSq (coordinate W (B b)) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [summed_coordinate, gram_entries_eq A B h]

end SixC1B
