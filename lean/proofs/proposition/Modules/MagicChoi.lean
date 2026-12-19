import FilterWhitening
import QuaternionRays

open Matrix
open scoped MatrixOrder ComplexOrder

namespace SixC1BMagicChoi

open QubitFeedback (BipartiteMatrix QubitMatrix firstMarginal secondMarginal)
open SixC1BQuaternion (QComplex)

abbrev Pair := Fin 2 × Fin 2

/-- The prescribed quaternion matrices, vectorized by row and column.
Each column has squared norm two. -/
noncomputable def magicFrame : Matrix Pair (Fin 4) ℂ :=
  Matrix.of fun ij j => QComplex (Pi.single j 1) ij.1 ij.2

theorem magicFrame_mulVec (z : Fin 4 → ℂ) (ij : Pair) :
    (magicFrame *ᵥ z) ij = QComplex z ij.1 ij.2 := by
  rcases ij with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [magicFrame, QComplex, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] <;>
    ring

theorem magicFrame_adjoint_mul : magicFrameᴴ * magicFrame = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [magicFrame, QComplex, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply, Matrix.one_apply, Complex.I_sq]

theorem magicFrame_mul_adjoint : magicFrame * magicFrameᴴ = (2 : ℂ) • 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [magicFrame, QComplex, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Pi.single_apply, Matrix.one_apply, Complex.I_sq]

private abbrev a : Pair := (0,0)
private abbrev b : Pair := (0,1)
private abbrev c : Pair := (1,0)
private abbrev d : Pair := (1,1)

private theorem hermitian_re {ι : Type*} {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (i j : ι) : (X i j).re = (X j i).re := by
  simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re (hX.apply j i)

private theorem hermitian_im {ι : Type*} {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (i j : ι) : -(X i j).im = (X j i).im := by
  simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im (hX.apply j i)

private theorem hermitian_diag_im {ι : Type*} {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (i : ι) : (X i i).im = 0 := by
  linarith [hermitian_im hX i i]

theorem magic_congruence_entry_im {ρ : BipartiteMatrix}
    (hρ : ρ.IsHermitian) {p q : ℝ}
    (hfirst : firstMarginal ρ = (p : ℂ) • (1 : QubitMatrix))
    (hsecond : secondMarginal ρ = (q : ℂ) • (1 : QubitMatrix))
    (i j : Fin 4) : ((magicFrameᴴ * ρ * magicFrame) i j).im = 0 := by
  have hfst := congrArg (fun X : QubitMatrix => X 0 1) hfirst
  have hsnd := congrArg (fun X : QubitMatrix => X 0 1) hsecond
  have hfst0 := congrArg (fun X : QubitMatrix => (X 0 0).re) hfirst
  have hfst1 := congrArg (fun X : QubitMatrix => (X 1 1).re) hfirst
  have hsnd0 := congrArg (fun X : QubitMatrix => (X 0 0).re) hsecond
  have hsnd1 := congrArg (fun X : QubitMatrix => (X 1 1).re) hsecond
  norm_num [firstMarginal, secondMarginal, Fin.sum_univ_two, Matrix.sum_apply,
    Matrix.submatrix_apply, Matrix.one_apply, Complex.add_re] at hfst hsnd hfst0 hfst1 hsnd0 hsnd1
  have hf_re := congrArg Complex.re hfst
  have hf_im := congrArg Complex.im hfst
  have hs_re := congrArg Complex.re hsnd
  have hs_im := congrArg Complex.im hsnd
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hf_re hf_im hs_re hs_im
  have hab_re := hermitian_re hρ a b
  have hac_re := hermitian_re hρ a c
  have had_re := hermitian_re hρ a d
  have hbc_re := hermitian_re hρ b c
  have hbd_re := hermitian_re hρ b d
  have hcd_re := hermitian_re hρ c d
  have hab_im := hermitian_im hρ a b
  have hac_im := hermitian_im hρ a c
  have had_im := hermitian_im hρ a d
  have hbc_im := hermitian_im hρ b c
  have hbd_im := hermitian_im hρ b d
  have hcd_im := hermitian_im hρ c d
  simp only [a,b,c,d] at hab_re hac_re had_re hbc_re hbd_re hcd_re hab_im hac_im had_im hbc_im hbd_im hcd_im
  fin_cases i <;> fin_cases j <;>
    norm_num [magicFrame, QComplex, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, hermitian_diag_im hρ] <;>
    linarith only [hfst0, hfst1, hsnd0, hsnd1, hf_re, hf_im, hs_re, hs_im,
      hab_re, hac_re, had_re, hbc_re, hbd_re, hcd_re,
      hab_im, hac_im, had_im, hbc_im, hbd_im, hcd_im]

private theorem magicFrame_injective : Function.Injective magicFrame.mulVec := by
  intro x y hxy
  have h := congrArg (fun z : Pair → ℂ => magicFrameᴴ *ᵥ z) hxy
  change magicFrameᴴ *ᵥ (magicFrame *ᵥ x) = magicFrameᴴ *ᵥ (magicFrame *ᵥ y) at h
  simp only [Matrix.mulVec_mulVec, magicFrame_adjoint_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h
  exact funext fun i => mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (congrFun h i)

private theorem posDef_map_re {ι : Type*} [Fintype ι] {X : Matrix ι ι ℂ}
    (hX : X.PosDef) (him : ∀ i j, (X i j).im = 0) : (X.map Complex.re).PosDef := by
  have hreal (i j : ι) : ((X i j).re : ℂ) = X i j :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (him i j).symm)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.IsHermitian.ext fun i j => by
      simpa only [Matrix.map_apply, star_trivial] using (hermitian_re hX.isHermitian j i)
  · intro x hx
    let cx := fun i => (x i : ℂ)
    have hcx : cx ≠ 0 := fun h => hx (funext fun i =>
      Complex.ofReal_injective (congrFun h i))
    have hpos := hX.re_dotProduct_pos hcx
    have hform : ((star x ⬝ᵥ (X.map Complex.re) *ᵥ x : ℝ) : ℂ) =
        star cx ⬝ᵥ X *ᵥ cx := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, hreal, cx, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← hform] at hpos
    simpa using hpos

/-- A positive definite two-qubit matrix with scalar marginals is a real
positive definite covariance in the unnormalized quaternion frame. -/
theorem exists_real_covariance {ρ : BipartiteMatrix} (hρ : ρ.PosDef) {p q : ℝ}
    (hfirst : firstMarginal ρ = (p : ℂ) • (1 : QubitMatrix))
    (hsecond : secondMarginal ρ = (q : ℂ) • (1 : QubitMatrix)) :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ, C.PosDef ∧
      magicFrame * C.map Complex.ofReal * magicFrameᴴ = ρ := by
  let X := magicFrameᴴ * ρ * magicFrame
  have hX : X.PosDef := hρ.conjTranspose_mul_mul_same magicFrame_injective
  have him := magic_congruence_entry_im hρ.isHermitian hfirst hsecond
  let C := (1 / 4 : ℝ) • X.map Complex.re
  refine ⟨C, (posDef_map_re hX him).smul (by norm_num), ?_⟩
  have hmap : C.map Complex.ofReal = (1 / 4 : ℂ) • X := by
    ext i j
    have hreal : ((X i j).re : ℂ) = X i j :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using (him i j).symm)
    simp only [C, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hreal]
  rw [hmap, Matrix.mul_smul, Matrix.smul_mul]
  have hmul : magicFrame * X * magicFrameᴴ =
      (magicFrame * magicFrameᴴ) * ρ * (magicFrame * magicFrameᴴ) := by
    simp only [X, Matrix.mul_assoc]
  rw [hmul, magicFrame_mul_adjoint, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, smul_smul]
  norm_num

end SixC1BMagicChoi
