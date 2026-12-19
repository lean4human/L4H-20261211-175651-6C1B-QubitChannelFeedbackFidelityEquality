import Choose

open Matrix Filter Set
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixC1B

/-- Mix a channel with a fixed represented noise channel. -/
noncomputable def mixedChannel (channel noise : M →ₗ[ℂ] M) (t : ℝ) : M →ₗ[ℂ] M :=
  (1-t) • channel + t • noise

private theorem kraus_norm_le_one {size : ℕ} (K : Fin size → M)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (a : Fin size) : ‖K a‖ ≤ 1 := by
  have hrest : (∑ b ∈ Finset.univ.erase a, (K b)ᴴ * K b).PosSemidef :=
    Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _
  have heq : (∑ b ∈ Finset.univ.erase a, (K b)ᴴ * K b) + (K a)ᴴ * K a = 1 :=
    (Finset.sum_erase_add _ (fun b => (K b)ᴴ * K b) (Finset.mem_univ a)).trans hK
  have hle : (K a)ᴴ * K a ≤ (1 : M) := by
    apply Matrix.le_iff.mpr
    rw [← heq, add_sub_cancel_right]
    exact hrest
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (Matrix.posSemidef_conjTranspose_mul_self (K a)).nonneg
  rw [norm_one, ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self] at hnorm
  nlinarith [norm_nonneg (K a)]

private noncomputable def scaleKraus (t : ℝ) (K : M) : M :=
  ((Real.sqrt t : ℝ) : ℂ) • K

private theorem scaleKraus_gram {t : ℝ} (ht : 0 ≤ t) (K : M) :
    (scaleKraus t K)ᴴ * scaleKraus t K = t • (Kᴴ * K) := by
  unfold scaleKraus
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt ht, Complex.coe_smul]

private theorem scaleKraus_action {t : ℝ} (ht : 0 ≤ t) (K X : M) :
    scaleKraus t K * X * (scaleKraus t K)ᴴ = t • (K * X * Kᴴ) := by
  unfold scaleKraus
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt ht,
    Complex.coe_smul]

private theorem scaleKraus_det {t : ℝ} (ht : 0 ≤ t) (K : M) :
    ‖(scaleKraus t K).det‖ = t * ‖K.det‖ := by
  rw [scaleKraus, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

private noncomputable def mixedKraus {size : ℕ} (K : Fin size → M) (D : Fin 4 → M) (t : ℝ) :
    Fin (size+4) → M :=
  Sum.elim (fun a => scaleKraus (1-t) (K a)) (fun b => scaleKraus t (D b)) ∘
    finSumFinEquiv.symm

private theorem sum_mixedKraus {S : Type*} [AddCommMonoid S] {size : ℕ}
    (K : Fin size → M) (D : Fin 4 → M) (t : ℝ) (f : M → S) :
    ∑ a, f (mixedKraus K D t a) =
      (∑ a, f (scaleKraus (1-t) (K a))) + ∑ b, f (scaleKraus t (D b)) := by
  let split := fun tag : Fin size ⊕ Fin 4 =>
    f (Sum.elim (fun a => scaleKraus (1-t) (K a)) (fun b => scaleKraus t (D b)) tag)
  calc
    _ = ∑ tag, split tag := finSumFinEquiv.symm.sum_comp split
    _ = _ := Fintype.sum_sum_type split

private theorem mixedKraus_represents {size : ℕ} {channel noise : M →ₗ[ℂ] M}
    (K : Fin size → M) (D : Fin 4 → M) (hK : Represents channel K) (hD : Represents noise D)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Represents (mixedChannel channel noise t) (mixedKraus K D t) := by
  have ht : 0 ≤ 1-t := sub_nonneg.mpr ht₁
  constructor
  · rw [sum_mixedKraus K D t (fun V => Vᴴ * V)]
    simp only [scaleKraus_gram ht, scaleKraus_gram ht₀,
      ← Finset.smul_sum, hK.1, hD.1, ← add_smul, sub_add_cancel, one_smul]
  · intro X
    rw [sum_mixedKraus K D t (fun V => V * X * Vᴴ)]
    simp only [scaleKraus_action ht, scaleKraus_action ht₀,
      ← Finset.smul_sum, hK.2 X, hD.2 X]
    rfl

/-- Concatenating scaled Kraus families represents a convex mixture. -/
theorem mixedChannel_has_representation {size : ℕ} {channel noise : M →ₗ[ℂ] M}
    {K : Fin size → M} {D : Fin 4 → M} (hK : Represents channel K) (hD : Represents noise D)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ family : Fin (size+4) → M, Represents (mixedChannel channel noise t) family :=
  ⟨mixedKraus K D t, mixedKraus_represents K D hK hD ht₀ ht₁⟩

private theorem mixedKraus_score {size : ℕ} (K : Fin size → M) (D : Fin 4 → M)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    determinantScore (mixedKraus K D t) =
      (1-t) * determinantScore K + t * determinantScore D := by
  unfold determinantScore
  rw [sum_mixedKraus K D t (fun V => ‖V.det‖)]
  simp only [scaleKraus_det (sub_nonneg.mpr ht₁),
    scaleKraus_det ht₀, ← Finset.mul_sum]

private theorem continuous_determinantScore {size : ℕ} :
    Continuous (fun K : Fin size → M => determinantScore K) := by
  unfold determinantScore
  fun_prop

/-- Optimal commuting four-term Kraus families for the perturbed channels give
an optimal commuting four-term Kraus family for their limiting channel. -/
theorem optimalFourKraus_of_mixed_limit
    (channel noise : M →ₗ[ℂ] M) (D : Fin 4 → M) (hD : Represents noise D)
    (ε : ℕ → ℝ) (hε₀ : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0))
    (hopt : ∀ k, ∃ K : Fin 4 → M, Represents (mixedChannel channel noise (ε k)) K ∧
      (∀ (size : ℕ) (other : Fin size → M),
        Represents (mixedChannel channel noise (ε k)) other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b))) :
    ∃ K : Fin 4 → M, Represents channel K ∧
      (∀ (size : ℕ) (other : Fin size → M), Represents channel other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b)) := by
  choose K hrepr hmax hcomm using hopt
  let : ProperSpace M := FiniteDimensional.proper ℂ M
  let compact := Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : M) 1)
  have hcompact : IsCompact compact := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hK : ∀ k, K k ∈ compact := by
    intro k
    refine Set.mem_pi.mpr fun a _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact kraus_norm_le_one (K k) (hrepr k).1 a
  obtain ⟨Klimit, _, subseq, hmono, hlimit⟩ := hcompact.isSeqCompact hK
  have hεlim : Tendsto (ε ∘ subseq) atTop (𝓝 0) := hε.comp hmono.tendsto_atTop
  refine ⟨Klimit, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hcont : Continuous (fun F : Fin 4 → M => ∑ a, (F a)ᴴ * F a) := by fun_prop
    have ht := (hcont.tendsto Klimit).comp hlimit
    have hconst (k : ℕ) :
        (∑ a, (K (subseq k) a)ᴴ * K (subseq k) a) = 1 := (hrepr (subseq k)).1
    change Tendsto (fun k => ∑ a, (K (subseq k) a)ᴴ * K (subseq k) a) atTop
      (𝓝 (∑ a, (Klimit a)ᴴ * Klimit a)) at ht
    simp only [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro X
    have hcont : Continuous (fun F : Fin 4 → M => ∑ a, F a * X * (F a)ᴴ) := by fun_prop
    have ht := (hcont.tendsto Klimit).comp hlimit
    have hm : Continuous (fun t : ℝ => (1-t) • channel X + t • noise X) := by fun_prop
    have htarget := (hm.tendsto 0).comp hεlim
    have heq (k : ℕ) : (∑ a, K (subseq k) a * X * (K (subseq k) a)ᴴ) =
        (1-ε (subseq k)) • channel X + ε (subseq k) • noise X := (hrepr (subseq k)).2 X
    change Tendsto (fun k => ∑ a, K (subseq k) a * X * (K (subseq k) a)ᴴ) atTop
      (𝓝 (∑ a, Klimit a * X * (Klimit a)ᴴ)) at ht
    simp only [heq] at ht
    change Tendsto (fun k => (1-ε (subseq k)) • channel X + ε (subseq k) • noise X)
      atTop (𝓝 ((1-(0 : ℝ)) • channel X + (0 : ℝ) • noise X)) at htarget
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using tendsto_nhds_unique ht htarget
  · intro size competitor hcompetitor
    have hcont : Continuous (fun t : ℝ =>
        (1-t)*determinantScore competitor + t*determinantScore D) := by fun_prop
    have hleft := (hcont.tendsto 0).comp hεlim
    have hright := (continuous_determinantScore.tendsto Klimit).comp hlimit
    have hcomp (k : ℕ) : (1-ε (subseq k))*determinantScore competitor +
        ε (subseq k)*determinantScore D ≤ determinantScore (K (subseq k)) := by
      rw [← mixedKraus_score competitor D (hε₀ (subseq k)).le (hε₁ (subseq k))]
      exact hmax (subseq k) _ _ (mixedKraus_represents competitor D hcompetitor hD
        (hε₀ (subseq k)).le (hε₁ (subseq k)))
    change Tendsto (fun k => (1-ε (subseq k))*determinantScore competitor +
      ε (subseq k)*determinantScore D) atTop
      (𝓝 ((1-0)*determinantScore competitor + 0*determinantScore D)) at hleft
    exact le_of_tendsto_of_tendsto' (by simpa using hleft) hright hcomp
  · intro a b
    have habs : Continuous (CFC.abs : M → M) := CFC.continuous_abs
    have hleft : Continuous (fun F : Fin 4 → M => CFC.abs (F a) * CFC.abs (F b)) :=
      (habs.comp (continuous_apply a)).mul (habs.comp (continuous_apply b))
    have hright : Continuous (fun F : Fin 4 → M => CFC.abs (F b) * CFC.abs (F a)) :=
      (habs.comp (continuous_apply b)).mul (habs.comp (continuous_apply a))
    have heq (k : ℕ) : CFC.abs (K (subseq k) a) * CFC.abs (K (subseq k) b) =
        CFC.abs (K (subseq k) b) * CFC.abs (K (subseq k) a) := (hcomm (subseq k) a b).eq
    have ht := (hleft.tendsto Klimit).comp hlimit
    change Tendsto (fun k => CFC.abs (K (subseq k) a) * CFC.abs (K (subseq k) b)) atTop
      (𝓝 (CFC.abs (Klimit a) * CFC.abs (Klimit b))) at ht
    simp only [heq] at ht
    exact tendsto_nhds_unique ht ((hright.tendsto Klimit).comp hlimit)

/-- The limiting family witnesses the optimal commuting hypothesis used by the
exact two-update supremum theorem. -/
theorem optimalCommutingKraus_of_depolarized_limit
    (channel noise : M →ₗ[ℂ] M) (D : Fin 4 → M) (hD : Represents noise D)
    (ε : ℕ → ℝ) (hε₀ : ∀ k, 0 < ε k) (hε₁ : ∀ k, ε k ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0))
    (hopt : ∀ k, ∃ K : Fin 4 → M, Represents (mixedChannel channel noise (ε k)) K ∧
      (∀ (size : ℕ) (other : Fin size → M),
        Represents (mixedChannel channel noise (ε k)) other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b))) :
    OptimalCommutingKraus channel :=
  ⟨4, optimalFourKraus_of_mixed_limit channel noise D hD ε hε₀ hε₁ hε hopt⟩

/-- The qubit channel sending (X) to (operatorname{Tr}(X)I/2). -/
noncomputable def completelyDepolarizing : M →ₗ[ℂ] M :=
  (Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight ((1/2 : ℂ) • (1 : M))

/-- Matrix units divided by the square root of two. -/
noncomputable def depolarizingKraus (k : Fin 4) : M :=
  let p := (finProdFinEquiv (m := 2) (n := 2)).symm k
  scaleKraus (1/2) (Matrix.single p.1 p.2 1)

private theorem sum_depolarizingKraus {S : Type*} [AddCommMonoid S] (f : M → S) :
    ∑ k, f (depolarizingKraus k) =
      ∑ i : Fin 2, ∑ j : Fin 2, f (scaleKraus (1/2) (Matrix.single i j 1)) := by
  calc
    _ = ∑ p : Fin 2 × Fin 2, f (scaleKraus (1/2) (Matrix.single p.1 p.2 1)) :=
      finProdFinEquiv.symm.sum_comp _
    _ = _ := Fintype.sum_prod_type _

theorem depolarizingKraus_represents : Represents completelyDepolarizing depolarizingKraus := by
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  constructor
  · rw [sum_depolarizingKraus (fun V => Vᴴ * V)]
    simp only [scaleKraus_gram hhalf, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Matrix.single, Matrix.one_apply, Matrix.smul_apply,
        Complex.real_smul]
  · intro X
    rw [sum_depolarizingKraus (fun V => V * X * Vᴴ)]
    simp only [scaleKraus_action hhalf, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_mul_single, one_mul, mul_one]
    change (∑ i : Fin 2, ∑ j : Fin 2, (1/2 : ℝ) • Matrix.single i i (X j j)) =
      X.trace • ((1/2 : ℂ) • (1 : M))
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Matrix.single, Matrix.one_apply, Matrix.smul_apply,
        Complex.real_smul, Matrix.trace, Matrix.diag] <;> ring

/-- A concrete sequence of completely depolarized perturbations with
pairwise commuting absolute values for each maximizing family. -/
theorem optimalCommutingKraus_of_explicit_depolarizing_limit_abs (channel : M →ₗ[ℂ] M)
    (hopt : ∀ k : ℕ, ∃ K : Fin 4 → M,
      Represents (mixedChannel channel completelyDepolarizing (1/((k : ℝ)+1))) K ∧
      (∀ (size : ℕ) (other : Fin size → M),
        Represents (mixedChannel channel completelyDepolarizing (1/((k : ℝ)+1))) other →
        determinantScore other ≤ determinantScore K) ∧
      ∀ a b, Commute (CFC.abs (K a)) (CFC.abs (K b))) :
    OptimalCommutingKraus channel := by
  apply optimalCommutingKraus_of_depolarized_limit channel completelyDepolarizing
    depolarizingKraus depolarizingKraus_represents (fun k => 1/((k : ℝ)+1)) _ _
    tendsto_one_div_add_atTop_nhds_zero_nat hopt
  · intro k
    positivity
  · intro k
    apply (div_le_one (by positivity)).2
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith

end SixC1B
