import Spectrum

open Matrix

namespace SixC1BCovariance

variable {ι : Type*} [Fintype ι]

noncomputable def pairing (M : Matrix ι ι ℝ) (v w : ι → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ w)

theorem pairing_symm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v w : ι → ℝ) :
    pairing M v w = pairing M w v := by
  unfold pairing
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.isSymm.eq, dotProduct_comm]

theorem pairing_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < pairing M v v := by
  simpa only [pairing, star_trivial, RCLike.re_to_real] using hM.re_dotProduct_pos hv

private theorem pairing_transpose_mul (A B : Matrix ι ι ℝ) (v w : ι → ℝ) :
    pairing (Aᵀ * B) v w = pairing B (A *ᵥ v) w := by
  unfold pairing
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem pairing_mul (A B : Matrix ι ι ℝ) (v w : ι → ℝ) :
    pairing (A * B) v w = pairing A v (B *ᵥ w) := by
  unfold pairing
  rw [Matrix.mulVec_mulVec]

private theorem pairing_neg (A : Matrix ι ι ℝ) (v w : ι → ℝ) :
    pairing (-A) v w = -pairing A v w := by
  simp only [pairing, Matrix.neg_mulVec, dotProduct_neg]

private theorem pairing_smul_left (A : Matrix ι ι ℝ) (x : ℝ) (v w : ι → ℝ) :
    pairing A (x • v) w = x * pairing A v w := by
  simp only [pairing, smul_dotProduct, smul_eq_mul]

theorem twice_pairing (G J : Matrix ι ι ℝ) (v w : ι → ℝ) :
    2 * pairing G v w = pairing (averaged G J) v w + pairing (difference G J) v w := by
  unfold pairing averaged difference
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  ring

variable [DecidableEq ι]

theorem complexStructure_sq_apply {J : Matrix ι ι ℝ} (hJ : J * J = -1) (v : ι → ℝ) :
    J *ᵥ (J *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem complexStructure_apply_ne_zero {J : Matrix ι ι ℝ} (hJ : J * J = -1)
    {v : ι → ℝ} (hv : v ≠ 0) : J *ᵥ v ≠ 0 := by
  intro h
  have hp := complexStructure_sq_apply hJ v
  rw [h, Matrix.mulVec_zero] at hp
  exact hv (neg_eq_zero.mp hp.symm)

theorem pairing_averaged_J_left (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) (v w : ι → ℝ) :
    pairing (averaged G J) (J *ᵥ v) w = -pairing (averaged G J) v (J *ᵥ w) := by
  rw [← pairing_transpose_mul, transpose_mul_averaged G hJ, pairing_neg, pairing_mul]

theorem pairing_averaged_J_both (G : Matrix ι ι ℝ) {J : Matrix ι ι ℝ}
    (hJ : J * J = -1) (v w : ι → ℝ) :
    pairing (averaged G J) (J *ᵥ v) (J *ᵥ w) = pairing (averaged G J) v w := by
  rw [← pairing_transpose_mul, ← pairing_mul, averaged_congruence G hJ]

theorem pairing_averaged_self_J {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) (v : ι → ℝ) :
    pairing (averaged G J) v (J *ᵥ v) = 0 := by
  have h := pairing_averaged_J_left G hJ v v
  rw [pairing_symm (averaged_posDef hG J).isHermitian (J *ᵥ v) v] at h
  linarith

theorem splitter_apply_J {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) {v : ι → ℝ} {eigenvalue : ℝ}
    (hEig : splitter G J *ᵥ v = eigenvalue • v) :
    splitter G J *ᵥ (J *ᵥ v) = (-eigenvalue) • (J *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, splitter_anticommutes hG hJ, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul, neg_smul]

theorem pairing_difference_of_eigenvector {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    {v : ι → ℝ} {eigenvalue : ℝ} (hEig : splitter G J *ᵥ v = eigenvalue • v)
    (w : ι → ℝ) :
    pairing (difference G J) v w = eigenvalue * pairing (averaged G J) v w := by
  rw [← transpose_splitter_mul_averaged hG, pairing_transpose_mul, hEig, pairing_smul_left]

theorem pairing_original_zero_of_eigenvector {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    {v w : ι → ℝ} {eigenvalue : ℝ}
    (hEig : splitter G J *ᵥ v = eigenvalue • v)
    (hzero : pairing (averaged G J) v w = 0) : pairing G v w = 0 := by
  have h := twice_pairing G J v w
  rw [pairing_difference_of_eigenvector hG hEig, hzero, mul_zero, add_zero] at h
  linarith

theorem pairing_original_self_J_of_eigenvector {G J : Matrix ι ι ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) {v : ι → ℝ} {eigenvalue : ℝ}
    (hEig : splitter G J *ᵥ v = eigenvalue • v) :
    pairing G v (J *ᵥ v) = 0 :=
  pairing_original_zero_of_eigenvector hG hEig (pairing_averaged_self_J hG hJ v)

private noncomputable def pairingLinearMap (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := pairing M v
  map_add' x y := by simp only [pairing, Matrix.mulVec_add, dotProduct_add]
  map_smul' a x := by simp only [pairing, Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply]

omit [DecidableEq ι] in
theorem exists_orthogonal_to_two (hι : 2 < Fintype.card ι) (M : Matrix ι ι ℝ)
    (x y : ι → ℝ) : ∃ w : ι → ℝ, w ≠ 0 ∧ pairing M x w = 0 ∧ pairing M y w = 0 := by
  let f := (pairingLinearMap M x).prod (pairingLinearMap M y)
  have hbound := Submodule.finrank_le f.range
  rw [Module.finrank_prod, Module.finrank_self] at hbound
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi] at hrank
  have hpos : 0 < Module.finrank ℝ f.ker := by omega
  let _ : Nontrivial f.ker := Module.finrank_pos_iff.mp hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : f.ker)
  have hne : (w : ι → ℝ) ≠ 0 := fun h => hw (Subtype.ext h)
  have hz : f (w : ι → ℝ) = 0 := w.property
  exact ⟨w, hne, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

theorem orthogonal_pair_J_invariant {G J : Matrix ι ι ℝ} (hJ : J * J = -1)
    {v w : ι → ℝ} (hv : pairing (averaged G J) v w = 0)
    (hJv : pairing (averaged G J) (J *ᵥ v) w = 0) :
    pairing (averaged G J) v (J *ᵥ w) = 0 ∧
    pairing (averaged G J) (J *ᵥ v) (J *ᵥ w) = 0 := by
  constructor
  · have h := pairing_averaged_J_left G hJ v w
    rw [hJv] at h
    linarith
  · rw [pairing_averaged_J_both G hJ, hv]

end SixC1BCovariance
