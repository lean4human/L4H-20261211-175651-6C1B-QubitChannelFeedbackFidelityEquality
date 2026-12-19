import Limit

open Matrix
open scoped BigOperators ComplexOrder

namespace SixC1B

/-- Unnormalized Choi matrix, with the output index first. -/
def channelChoi (channel : M →ₗ[ℂ] M) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => channel (Matrix.single p.2 q.2 1) p.1 q.1

private theorem kraus_single_apply (K : M) (a b i j : Fin 2) :
    (K * Matrix.single i j 1 * Kᴴ : M) a b = K a i * star (K b j) := by
  have h (t : Fin 2) :
      (K * Matrix.single i j 1 : M) a t = if t = j then K a i else 0 := by
    by_cases ht : t = j
    · subst t
      simp
    · simp [ht]
  rw [Matrix.mul_apply]
  simp [h, ite_mul]

/-- The Choi matrix of a Kraus representation is a sum of vector outer products. -/
theorem channelChoi_eq_sum_kraus {channel : M →ₗ[ℂ] M} {size : ℕ} {K : Fin size → M}
    (hK : Represents channel K) :
    channelChoi channel =
      ∑ a, Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => K a p.1 p.2)
        (star (fun p : Fin 2 × Fin 2 => K a p.1 p.2)) := by
  ext p q
  change channel (Matrix.single p.2 q.2 1) p.1 q.1 = _
  rw [← hK.2]
  simp [Matrix.sum_apply, Matrix.vecMulVec, kraus_single_apply]

theorem channelChoi_posSemidef {channel : M →ₗ[ℂ] M} {size : ℕ} {K : Fin size → M}
    (hK : Represents channel K) : (channelChoi channel).PosSemidef := by
  rw [channelChoi_eq_sum_kraus hK]
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _

/-- For dimension two the completely depolarizing Choi matrix is half the identity. -/
theorem channelChoi_completelyDepolarizing :
    channelChoi completelyDepolarizing =
      (1/2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext p q
  change ((Matrix.single p.2 q.2 1 : M).trace • ((1/2 : ℂ) • (1 : M))) p.1 q.1 = _
  by_cases hout : p.1 = q.1 <;> by_cases hin : p.2 = q.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, hout, hin, Complex.real_smul]

theorem channelChoi_mixedChannel (channel noise : M →ₗ[ℂ] M) (ε : ℝ) :
    channelChoi (mixedChannel channel noise ε) =
      (1-ε) • channelChoi channel + ε • channelChoi noise := by
  ext p q
  rfl

/-- Mixing with any positive fraction of the depolarizing channel gives
a strictly positive Choi matrix. -/
theorem channelChoi_depolarized_posDef {channel : M →ₗ[ℂ] M} {size : ℕ} {K : Fin size → M}
    (hK : Represents channel K) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1) :
    (channelChoi (mixedChannel channel completelyDepolarizing ε)).PosDef := by
  rw [channelChoi_mixedChannel, channelChoi_completelyDepolarizing]
  have h₁ := (channelChoi_posSemidef hK).smul (sub_nonneg.mpr hle)
  have h₂ : ((1/2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  exact Matrix.PosDef.posSemidef_add h₁ (h₂.smul hε)

/-- The positive Choi perturbation has a finite trace-preserving Kraus representation. -/
theorem depolarized_has_representation {channel : M →ₗ[ℂ] M} {size : ℕ} {K : Fin size → M}
    (hK : Represents channel K) {ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ 1) :
    ∃ family : Fin (size+4) → M, Represents (mixedChannel channel completelyDepolarizing ε) family :=
  mixedChannel_has_representation hK depolarizingKraus_represents hε hle

end SixC1B
