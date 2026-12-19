import MagicChoi
import FilteredKraus

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SixC1BChoiTransfer

open QubitFeedback (QubitMatrix BipartiteMatrix detOnePositive filteredState sqrt_posDef_of_mem)
open SixC1BQuaternion (Q QComplex)
open SixC1BMagicChoi (magicFrame magicFrame_mulVec)

abbrev Pair := Fin 2 × Fin 2

/-- Output-first vectorization, with pair index (output,input). -/
def vecOut (K : QubitMatrix) : Pair → ℂ := fun ij => K ij.1 ij.2

/-- Unnormalized Choi matrix of a finite Kraus family. -/
def krausChoi {ι : Type*} [Fintype ι] (K : ι → QubitMatrix) : BipartiteMatrix :=
  ∑ a, Matrix.vecMulVec (vecOut (K a)) (star (vecOut (K a)))

theorem krausChoi_apply {ι : Type*} [Fintype ι] (K : ι → QubitMatrix)
    (i j k l : Fin 2) :
    krausChoi K (i,j) (k,l) = ∑ a, K a i j * star (K a k l) := by
  simp [krausChoi, Matrix.sum_apply, Matrix.vecMulVec_apply, vecOut]

theorem kernel_entry {ι : Type*} [Fintype ι] (K : ι → QubitMatrix) (X : QubitMatrix)
    (i k : Fin 2) :
    (∑ a, K a * X * (K a)ᴴ) i k =
      ∑ j, ∑ l, krausChoi K (i,j) (k,l) * X j l := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ j : Fin 2, ∑ l : Fin 2, (K a i j * star (K a k l)) * X j l := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp only [krausChoi_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]

theorem kernel_eq_of_choi_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → QubitMatrix) (L : κ → QubitMatrix)
    (h : krausChoi K = krausChoi L) (X : QubitMatrix) :
    (∑ a, K a * X * (K a)ᴴ) = ∑ b, L b * X * (L b)ᴴ := by
  ext i k
  rw [kernel_entry, kernel_entry, h]

/-- Transposing the input marginal gives the sum of input effects. -/
theorem gram_sum_entry {ι : Type*} [Fintype ι] (K : ι → QubitMatrix) (i j : Fin 2) :
    (∑ a, (K a)ᴴ * K a) i j = ∑ k, krausChoi K (k,j) (k,i) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, krausChoi_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem gram_sum_eq_of_choi_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → QubitMatrix) (L : κ → QubitMatrix)
    (h : krausChoi K = krausChoi L) :
    (∑ a, (K a)ᴴ * K a) = ∑ b, (L b)ᴴ * L b := by
  ext i j
  rw [gram_sum_entry, gram_sum_entry, h]

theorem represents_of_choi_eq {size₁ size₂ : ℕ}
    {channel : QubitMatrix →ₗ[ℂ] QubitMatrix}
    (K : Fin size₁ → QubitMatrix) (L : Fin size₂ → QubitMatrix)
    (h : krausChoi K = krausChoi L) (hrep : SixC1B.Represents channel L) :
    SixC1B.Represents channel K :=
  ⟨(gram_sum_eq_of_choi_eq K L h).trans hrep.1,
    fun X => (kernel_eq_of_choi_eq K L h X).trans (hrep.2 X)⟩

theorem vecOut_sandwich (L K R : QubitMatrix) :
    vecOut (L * K * R) = (L ⊗ₖ Rᵀ) *ᵥ vecOut K := by
  change Matrix.vec (L * K * R)ᵀ = (L ⊗ₖ Rᵀ) *ᵥ Matrix.vec Kᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
  exact (Matrix.kronecker_mulVec_vec Rᵀ Kᵀ L).symm

private theorem outer_congruence (P : BipartiteMatrix) (v : Pair → ℂ) :
    P * Matrix.vecMulVec v (star v) * Pᴴ =
      Matrix.vecMulVec (P *ᵥ v) (star (P *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- The exact Choi transformation under a left and right filter. -/
theorem krausChoi_sandwich {ι : Type*} [Fintype ι]
    (K : ι → QubitMatrix) (L R : QubitMatrix) :
    krausChoi (fun a => L * K a * R) =
      (L ⊗ₖ Rᵀ) * krausChoi K * (L ⊗ₖ Rᵀ)ᴴ := by
  unfold krausChoi
  simp_rw [vecOut_sandwich, Matrix.mul_sum, Matrix.sum_mul, outer_congruence]

/-- Undo whitening with the output filter on the left and the transposed
input filter on the right. For this identity F,G need only be invertible. -/
theorem krausChoi_unfilter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → QubitMatrix) (W : κ → QubitMatrix)
    (F G : QubitMatrix) (hF : IsUnit F.det) (hG : IsUnit G.det)
    (hW : krausChoi W = (F ⊗ₖ G) * krausChoi K * (F ⊗ₖ G)ᴴ) :
    krausChoi (fun a => F⁻¹ * W a * (G⁻¹)ᵀ) = krausChoi K := by
  rw [krausChoi_sandwich, Matrix.transpose_transpose, hW]
  have hleft : (F⁻¹ ⊗ₖ G⁻¹) * (F ⊗ₖ G) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hF,
      Matrix.nonsing_inv_mul _ hG, Matrix.one_kronecker_one]
  have hright : (F ⊗ₖ G)ᴴ * (F⁻¹ ⊗ₖ G⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hleft, Matrix.conjTranspose_one]
  calc
    _ = ((F⁻¹ ⊗ₖ G⁻¹) * (F ⊗ₖ G)) * krausChoi K *
        ((F ⊗ₖ G)ᴴ * (F⁻¹ ⊗ₖ G⁻¹)ᴴ) := by noncomm_ring
    _ = _ := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]

/-- Specialization to the positive whitening filters of FilterWhitening. -/
theorem krausChoi_unwhiten {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → QubitMatrix) (W : κ → QubitMatrix)
    {A B : QubitMatrix} (hA : A ∈ detOnePositive) (hB : B ∈ detOnePositive)
    (hW : krausChoi W = filteredState (krausChoi K) A B) :
    krausChoi (fun a => (CFC.sqrt A)⁻¹ * W a * ((CFC.sqrt B)⁻¹)ᵀ) =
      krausChoi K := by
  have hF := sqrt_posDef_of_mem hA
  have hG := sqrt_posDef_of_mem hB
  have hHerm : (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ =
      CFC.sqrt A ⊗ₖ CFC.sqrt B := (hF.kronecker hG).isHermitian.eq
  apply krausChoi_unfilter K W (CFC.sqrt A) (CFC.sqrt B)
    ((Matrix.isUnit_iff_isUnit_det _).mp hF.isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  simpa only [hHerm, filteredState] using hW

theorem represents_unwhiten {size₁ size₂ : ℕ}
    {channel : QubitMatrix →ₗ[ℂ] QubitMatrix}
    (K : Fin size₁ → QubitMatrix) (W : Fin size₂ → QubitMatrix)
    {A B : QubitMatrix} (hA : A ∈ detOnePositive) (hB : B ∈ detOnePositive)
    (hK : SixC1B.Represents channel K)
    (hW : krausChoi W = filteredState (krausChoi K) A B) :
    SixC1B.Represents channel
      (fun a => (CFC.sqrt A)⁻¹ * W a * ((CFC.sqrt B)⁻¹)ᵀ) :=
  represents_of_choi_eq _ K (krausChoi_unwhiten K W hA hB hW) hK

/-- The exact normalization of the real covariance in the unnormalized
magic frame. No factor of two is inserted in the columns. -/
theorem krausChoi_magic_covariance {size : ℕ} (q : Fin size → Fin 4 → ℝ) :
    krausChoi (fun a => Q (q a)) =
      magicFrame * (SixC1B.covariance q).map (fun x : ℝ => (x : ℂ)) * magicFrameᴴ := by
  let z (a : Fin size) (i : Fin 4) : ℂ := q a i
  have hz (a : Fin size) : vecOut (Q (q a)) = magicFrame *ᵥ z a := by
    funext ij
    exact (magicFrame_mulVec (z a) ij).symm
  have hcov : (SixC1B.covariance q).map (fun x : ℝ => (x : ℂ)) =
      ∑ a, Matrix.vecMulVec (z a) (star (z a)) := by
    ext i j
    simp [SixC1B.covariance, Matrix.sum_apply, Matrix.vecMulVec_apply, z]
  rw [hcov]
  unfold krausChoi
  simp_rw [hz, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- The conversion used by the full-rank assembly after the real covariance
has been factorized and the positive local filters have been inverted. -/
theorem represents_of_whitened_magic_covariance {size₁ size₂ : ℕ}
    {channel : QubitMatrix →ₗ[ℂ] QubitMatrix}
    (K : Fin size₁ → QubitMatrix) (q : Fin size₂ → Fin 4 → ℝ)
    {A B : QubitMatrix} (hA : A ∈ detOnePositive) (hB : B ∈ detOnePositive)
    (hK : SixC1B.Represents channel K)
    (hW : magicFrame * (SixC1B.covariance q).map (fun x : ℝ => (x : ℂ)) *
      magicFrameᴴ = filteredState (krausChoi K) A B) :
    SixC1B.Represents channel
      (fun a => (CFC.sqrt A)⁻¹ * Q (q a) * ((CFC.sqrt B)⁻¹)ᵀ) := by
  apply represents_unwhiten K (fun a => Q (q a)) hA hB hK
  rw [krausChoi_magic_covariance, hW]

end SixC1BChoiTransfer
