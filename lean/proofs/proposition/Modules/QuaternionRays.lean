import Mathlib

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixC1BQuaternion

abbrev Coordinates := Fin 4 → ℝ
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Complex-linear extension of the specified magic basis. -/
def QComplex (q : Fin 4 → ℂ) : QubitMatrix :=
  !![q 0 + Complex.I * q 3, q 2 + Complex.I * q 1;
    -q 2 + Complex.I * q 1, q 0 - Complex.I * q 3]

def Q (q : Coordinates) : QubitMatrix := QComplex (fun i => (q i : ℂ))

/-- Euclidean squared norm on real quaternion coordinates. -/
def normSq (q : Coordinates) : ℝ := ∑ i, q i ^ 2

def e0 : Coordinates := ![1, 0, 0, 0]

/-- Left multiplication for the convention Q(e₁) Q(e₂) = -Q(e₃). -/
def leftMul (u : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u 0, -u 1, -u 2, -u 3;
     u 1, u 0, u 3, -u 2;
     u 2, -u 3, u 0, u 1;
     u 3, u 2, -u 1, u 0]

def qmul (u v : Coordinates) : Coordinates := leftMul u *ᵥ v

theorem Q_add (u v : Coordinates) : Q (u + v) = Q u + Q v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, QComplex, Pi.add_apply, Complex.ofReal_add] <;> ring

theorem Q_smul (r : ℝ) (u : Coordinates) : Q (r • u) = r • Q u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, QComplex, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul] <;> ring

def QLinear : Coordinates →ₗ[ℝ] QubitMatrix where
  toFun := Q
  map_add' := Q_add
  map_smul' := Q_smul

@[simp] theorem QLinear_apply (q : Coordinates) : QLinear q = Q q := rfl

theorem Q_e0 : Q e0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, QComplex, e0, Matrix.one_apply]

theorem det_QComplex (q : Fin 4 → ℂ) :
    (QComplex q).det = ∑ i, q i ^ 2 := by
  rw [Matrix.det_fin_two]
  change (q 0 + Complex.I * q 3) * (q 0 - Complex.I * q 3) -
    (q 2 + Complex.I * q 1) * (-q 2 + Complex.I * q 1) = _
  rw [Fin.sum_univ_four]
  calc
    _ = q 0 ^ 2 + q 2 ^ 2 - Complex.I ^ 2 * (q 1 ^ 2 + q 3 ^ 2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem det_Q (q : Coordinates) : (Q q).det = (normSq q : ℂ) := by
  unfold Q normSq
  rw [det_QComplex]
  simp

theorem Q_gram (q : Coordinates) : (Q q)ᴴ * Q q = normSq q • (1 : QubitMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Q, QComplex, normSq, Matrix.mul_apply, pow_two,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

theorem Q_mul (u v : Coordinates) : Q (qmul u v) = Q u * Q v := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Q, QComplex, qmul, leftMul, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;> ring

theorem Q_pure_conjTranspose {u : Coordinates} (hpure : u 0 = 0) :
    (Q u)ᴴ = - Q u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Q, QComplex, hpure, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem leftMul_sq {u : Coordinates} (hpure : u 0 = 0) (hunit : normSq u = 1) :
    leftMul u * leftMul u = -1 := by
  have hu := hunit
  simp [normSq, Fin.sum_univ_four, hpure] at hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMul, Matrix.mul_apply, Fin.sum_univ_four, hpure] <;>
    nlinarith [hu]

theorem normSq_plane_phase {u : Coordinates} (hpure : u 0 = 0)
    (hunit : normSq u = 1) (x y : ℝ) :
    normSq (x • e0 + y • u) = x ^ 2 + y ^ 2 := by
  have hu := hunit
  simp [normSq, Fin.sum_univ_four, hpure] at hu
  simp [normSq, e0, Fin.sum_univ_four, hpure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = x ^ 2 + y ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
    _ = _ := by rw [hu]; ring

/-- Quaternion plane identity, valid for any matrix G commuting with Q(u). -/
theorem Q_gram_ray (G : QubitMatrix) {u : Coordinates} (hpure : u 0 = 0)
    (hunit : normSq u = 1) (hcomm : Commute (Q u) G)
    (v : Coordinates) (x y : ℝ) :
    (Q (x • v + y • qmul u v))ᴴ * G * Q (x • v + y • qmul u v) =
      (x ^ 2 + y ^ 2) • ((Q v)ᴴ * G * Q v) := by
  let p := x • e0 + y • u
  have hp : Q p = x • (1 : QubitMatrix) + y • Q u := by
    simp only [p, Q_add, Q_smul, Q_e0]
  have hpc : Commute (Q p) G := by
    rw [hp]
    exact ((Commute.one_left G).smul_left x).add_left (hcomm.smul_left y)
  have hqp : Q (x • v + y • qmul u v) = Q p * Q v := by
    rw [Q_add, Q_smul, Q_smul, Q_mul, hp, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have hphase : (Q p)ᴴ * G * Q p = (x ^ 2 + y ^ 2) • G := by
    calc
      _ = (Q p)ᴴ * (G * Q p) := by rw [Matrix.mul_assoc]
      _ = (Q p)ᴴ * (Q p * G) := by rw [hpc.eq]
      _ = ((Q p)ᴴ * Q p) * G := by rw [Matrix.mul_assoc]
      _ = _ := by
        rw [Q_gram, normSq_plane_phase hpure hunit, Matrix.smul_mul, Matrix.one_mul]
  rw [hqp, Matrix.conjTranspose_mul]
  calc
    _ = (Q v)ᴴ * ((Q p)ᴴ * G * Q p) * Q v := by noncomm_ring
    _ = _ := by rw [hphase, Matrix.mul_smul, Matrix.smul_mul]

/-- The Gram ray after both local invertible filters. The result also holds
for singular filters, since the identity needs no inverses. -/
theorem filtered_gram_ray (A B : QubitMatrix) {u : Coordinates}
    (hpure : u 0 = 0) (hunit : normSq u = 1)
    (hcomm : Commute (Q u) (Aᴴ * A)) (v : Coordinates) (x y : ℝ) :
    (A * Q (x • v + y • qmul u v) * B)ᴴ *
        (A * Q (x • v + y • qmul u v) * B) =
      (x ^ 2 + y ^ 2) • ((A * Q v * B)ᴴ * (A * Q v * B)) := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = Bᴴ * ((Q (x • v + y • qmul u v))ᴴ * (Aᴴ * A) *
        Q (x • v + y • qmul u v)) * B := by noncomm_ring
    _ = Bᴴ * ((x ^ 2 + y ^ 2) • ((Q v)ᴴ * (Aᴴ * A) * Q v)) * B := by
      rw [Q_gram_ray _ hpure hunit hcomm]
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1; noncomm_ring


/-- A finite family on two nonnegative rays whose total is the identity
has commuting effects. Allows zero weights and zero generating matrices. -/
theorem commute_of_two_rays {ι : Type*} [Fintype ι] (E : ι → QubitMatrix)
    (P R : QubitMatrix)
    (hrays : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ (E i = c • P ∨ E i = c • R))
    (hsum : ∑ i, E i = 1) : ∀ i j, Commute (E i) (E j) := by
  classical
  choose c hc he using hrays
  let a (i : ι) := if E i = c i • P then c i else 0
  let b (i : ι) := if E i = c i • P then 0 else c i
  have hb (i : ι) : 0 ≤ b i := by
    unfold b
    split <;> simp [hc i]
  have hE (i : ι) : E i = a i • P + b i • R := by
    by_cases hi : E i = c i • P
    · simp [a, b, hi]
    · simpa [a, b, hi] using (he i).resolve_left hi
  have htot : (∑ i, a i) • P + (∑ i, b i) • R = 1 := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    simpa only [← hE] using hsum
  by_cases hzero : (∑ i, b i) = 0
  · have hbzero (i : ι) : b i = 0 := by
      have hl := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
        (Finset.mem_univ i)
      linarith [hb i]
    intro i j
    simp only [hE i, hE j, hbzero i, hbzero j, zero_smul, add_zero]
    exact ((Commute.refl P).smul_left (a i)).smul_right (a j)
  · have hpr : Commute P R := by
      have h := (Commute.one_right P).sub_right
        ((Commute.refl P).smul_right (∑ i, a i))
      rw [← htot, add_sub_cancel_left] at h
      exact (Commute.smul_right_iff₀ hzero).mp h
    intro i j
    rw [hE i, hE j]
    exact ((((Commute.refl P).smul_left (a i)).smul_right (a j)).add_right
        ((hpr.smul_left (a i)).smul_right (b j))).add_left
      (((hpr.symm.smul_left (b i)).smul_right (a j)).add_right
        (((Commute.refl R).smul_left (b i)).smul_right (b j)))

theorem commute_abs_of_gram_commute (A B : QubitMatrix)
    (h : Commute (Aᴴ * A) (Bᴴ * B)) : Commute (CFC.abs A) (CFC.abs B) := by
  change Commute (CFC.sqrt (Aᴴ * A)) (CFC.sqrt (Bᴴ * B))
  unfold CFC.sqrt
  exact ((h.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt).symm

theorem commute_abs_of_two_rays {ι : Type*} [Fintype ι]
    (K : ι → QubitMatrix) (P R : QubitMatrix)
    (hrays : ∀ i, ∃ c : ℝ, 0 ≤ c ∧
      ((K i)ᴴ * K i = c • P ∨ (K i)ᴴ * K i = c • R))
    (hsum : ∑ i, (K i)ᴴ * K i = 1) :
    ∀ i j, Commute (CFC.abs (K i)) (CFC.abs (K j)) := by
  intro i j
  exact commute_abs_of_gram_commute _ _ (commute_of_two_rays _ P R hrays hsum i j)

/-- A pure unit quaternion whose matrix commutes with a Hermitian matrix. -/
theorem exists_unit_pure_commute (G : QubitMatrix) (hG : G.IsHermitian) :
    ∃ u : Coordinates, u 0 = 0 ∧ normSq u = 1 ∧ Commute (Q u) G := by
  have hent (i j : Fin 2) : star (G j i) = G i j :=
    congrFun (congrFun hG.eq i) j
  have h00 : (G 0 0).im = 0 := by
    have h := congrArg Complex.im (hent 0 0)
    simp at h
    linarith
  have h11 : (G 1 1).im = 0 := by
    have h := congrArg Complex.im (hent 1 1)
    simp at h
    linarith
  have h10re : (G 1 0).re = (G 0 1).re := by
    simpa using congrArg Complex.re (hent 0 1)
  have h10im : (G 1 0).im = -(G 0 1).im := by
    have h := congrArg Complex.im (hent 0 1)
    simp at h
    linarith
  let w : Coordinates := ![0, (G 0 1).re, -(G 0 1).im,
    ((G 0 0).re - (G 1 1).re) / 2]
  let t : ℝ := ((G 0 0).re + (G 1 1).re) / 2
  have hw : Q w = Complex.I • (G - (t : ℂ) • (1 : QubitMatrix)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Q, QComplex, w, t, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        h00, h11, h10re, h10im] <;> ring
  have hcommw : Commute (Q w) G := by
    rw [hw]
    exact ((Commute.refl G).sub_left ((Commute.one_left G).smul_left (t : ℂ))).smul_left Complex.I
  by_cases hwzero : w = 0
  · have hQzero : Q w = 0 := by
      rw [hwzero]
      exact QLinear.map_zero
    have hz : Complex.I • (G - (t : ℂ) • (1 : QubitMatrix)) = 0 := hw.symm.trans hQzero
    have hgscalar : G = (t : ℂ) • (1 : QubitMatrix) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
    refine ⟨![0, 1, 0, 0], rfl, ?_, ?_⟩
    · norm_num [normSq, Fin.sum_univ_four]
    · rw [hgscalar]
      exact (Commute.one_right _).smul_right _
  · have hwpos : 0 < normSq w := by
      have hex : ∃ i, w i ≠ 0 := by
        by_contra! h
        exact hwzero (funext h)
      obtain ⟨i, hi⟩ := hex
      exact (sq_pos_of_ne_zero hi).trans_le
        (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j)) (Finset.mem_univ i))
    let c := (Real.sqrt (normSq w))⁻¹
    refine ⟨c • w, ?_, ?_, ?_⟩
    · change c * w 0 = 0
      simp [w]
    · have hs : normSq (c • w) = c ^ 2 * normSq w := by
        simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
      rw [hs, show c = (Real.sqrt (normSq w))⁻¹ from rfl, inv_pow,
        Real.sq_sqrt hwpos.le, inv_mul_cancel₀ hwpos.ne']
    · rw [Q_smul]
      exact hcommw.smul_left c

theorem exists_unit_pure_commute_gram (A : QubitMatrix) :
    ∃ u : Coordinates, u 0 = 0 ∧ normSq u = 1 ∧ Commute (Q u) (Aᴴ * A) :=
  exists_unit_pure_commute _ (Matrix.isHermitian_conjTranspose_mul_self A)

/-- Connect the two invariant quaternion planes to commuting polar positive
parts of the filtered family. The plane membership is given by coordinates. -/
theorem filtered_abs_commute_of_two_planes {ι : Type*} [Fintype ι]
    (A B : QubitMatrix) {u : Coordinates} (hpure : u 0 = 0)
    (hunit : normSq u = 1) (hcomm : Commute (Q u) (Aᴴ * A))
    (q : ι → Coordinates) (v w : Coordinates)
    (hplanes : ∀ i, (∃ x y : ℝ, q i = x • v + y • qmul u v) ∨
      (∃ x y : ℝ, q i = x • w + y • qmul u w))
    (hsum : ∑ i, (A * Q (q i) * B)ᴴ * (A * Q (q i) * B) = 1) :
    ∀ i j, Commute (CFC.abs (A * Q (q i) * B))
      (CFC.abs (A * Q (q j) * B)) := by
  apply commute_abs_of_two_rays (fun i => A * Q (q i) * B)
    ((A * Q v * B)ᴴ * (A * Q v * B)) ((A * Q w * B)ᴴ * (A * Q w * B))
    _ hsum
  intro i
  rcases hplanes i with ⟨x, y, hi⟩ | ⟨x, y, hi⟩
  · exact ⟨x ^ 2 + y ^ 2, by positivity, Or.inl (by
      rw [hi, filtered_gram_ray A B hpure hunit hcomm])⟩
  · exact ⟨x ^ 2 + y ^ 2, by positivity, Or.inr (by
      rw [hi, filtered_gram_ray A B hpure hunit hcomm])⟩

end SixC1BQuaternion
