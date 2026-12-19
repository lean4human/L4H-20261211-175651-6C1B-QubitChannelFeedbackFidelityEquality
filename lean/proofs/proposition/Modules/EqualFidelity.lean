import FullRank
import ChoiTransfer
import FilteredKraus

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixC1B

open QubitFeedback
open SixC1BChoiTransfer (krausChoi)
open SixC1BQuaternion (Q)

theorem optimalFour_of_posDef_choi (channel : M →ₗ[ℂ] M) {size : ℕ}
    (input : Fin size → M) (hrep : Represents channel input)
    (hpos : (channelChoi channel).PosDef) :
    ∃ K : Fin 4 → M, Represents channel K ∧
      (∀ otherSize (other : Fin otherSize → M), Represents channel other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b)) := by
  have hchoi : channelChoi channel = krausChoi input := channelChoi_eq_sum_kraus hrep
  rw [hchoi] at hpos
  obtain ⟨A, B, hA, hB, hwhite, a, b, ha, hb⟩ := exists_locally_whitened hpos
  obtain ⟨C, hC, hmagic⟩ := SixC1BMagicChoi.exists_real_covariance hwhite ha hb
  let q := (CFC.sqrt C).col
  have hc : covariance q = C := covariance_sqrt_cols C hC.posSemidef
  have hf : (CFC.sqrt A).PosDef := sqrt_posDef_of_mem hA
  have hg : (CFC.sqrt B).PosDef := sqrt_posDef_of_mem hB
  have hl : IsUnit ((CFC.sqrt A)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hf.inv.isUnit
  have hr : IsUnit (((CFC.sqrt B)⁻¹)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hg.inv.isUnit
  have hrepr := SixC1BChoiTransfer.represents_of_whitened_magic_covariance input q hA hB hrep
    (by rw [hc]; exact hmagic)
  exact optimal_of_filtered_covariance channel _ _ hl hr q (hc.symm ▸ hC) hrepr

theorem optimal_for_every_channel (channel : M →ₗ[ℂ] M)
    (h : ∃ (size : ℕ) (K : Fin size → M), Represents channel K) :
    OptimalCommutingKraus channel := by
  obtain ⟨size, K, hK⟩ := h
  apply optimalCommutingKraus_of_explicit_depolarizing_limit_abs channel
  intro k
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hεle : ε ≤ 1 := by
    unfold ε
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨F, hF⟩ := depolarized_has_representation hK hε.le hεle
  exact optimalFour_of_posDef_choi _ F hF (channelChoi_depolarized_posDef hK hε hεle)

end SixC1B
