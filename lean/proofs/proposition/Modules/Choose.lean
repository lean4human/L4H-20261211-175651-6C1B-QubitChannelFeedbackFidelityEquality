import Schedules

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixC1B

def Represents (channel : M →ₗ[ℂ] M) {size : ℕ} (kraus : Fin size → M) : Prop :=
  (∑ a, (kraus a)ᴴ * kraus a) = 1 ∧
    ∀ input : M, (∑ a, kraus a * input * (kraus a)ᴴ) = channel input

noncomputable def fidelityValues (update : M → M → M) (channel : M →ₗ[ℂ] M)
    (n : ℕ) : Set ℝ :=
  { v | ∃ (sizes : Fin n → ℕ) (kraus : (i : Fin n) → Fin (sizes i) → M),
    (∀ i, Represents channel (kraus i)) ∧ v = scheduleFidelity update kraus }

def OptimalCommutingKraus (channel : M →ₗ[ℂ] M) : Prop :=
  ∃ (size : ℕ) (kraus : Fin size → M), Represents channel kraus ∧
    (∀ (otherSize : ℕ) (other : Fin otherSize → M),
      Represents channel other → determinantScore other ≤ determinantScore kraus) ∧
    ∀ a b, Commute (CFC.abs (kraus a)) (CFC.abs (kraus b))

private theorem determinantScore_nonneg {size : ℕ} (kraus : Fin size → M) :
    0 ≤ determinantScore kraus :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- A determinant-score maximizer whose absolute values commute attains both
fidelity suprema when used at every stage. -/
theorem suprema_eq_of_optimal_commuting (channel : M →ₗ[ℂ] M)
    (hopt : OptimalCommutingKraus channel) (n : ℕ) :
    sSup (fidelityValues bayes channel n) = sSup (fidelityValues markov channel n) := by
  obtain ⟨size, K, hK, hmax, hcomm⟩ := hopt
  let bound := (1 + determinantScore K ^ n) / 2
  let repeatK : (i : Fin n) → Fin ((fun _ : Fin n => size) i) → M := fun _ => K
  have hreps : ∀ i : Fin n, Represents channel (repeatK i) := fun _ => hK
  have hrepeated : (∏ i : Fin n, determinantScore (repeatK i)) = determinantScore K ^ n := by
    simp [repeatK]
  have hbound {sizes : Fin n → ℕ} (kraus : (i : Fin n) → Fin (sizes i) → M)
      (hrepr : ∀ i, Represents channel (kraus i)) :
      (1 + ∏ i, determinantScore (kraus i)) / 2 ≤ bound := by
    have hprod : (∏ i, determinantScore (kraus i)) ≤ ∏ _ : Fin n, determinantScore K :=
      Finset.prod_le_prod₀ (fun i _ => determinantScore_nonneg (kraus i))
        (fun i _ => hmax (sizes i) (kraus i) (hrepr i))
    change (1 + ∏ i, determinantScore (kraus i)) / 2 ≤ (1 + determinantScore K ^ n) / 2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    linarith only [hprod]
  have hBayes : IsGreatest (fidelityValues bayes channel n) bound := by
    constructor
    · refine ⟨fun _ => size, repeatK, hreps, ?_⟩
      rw [bayes_score repeatK (fun i => (hreps i).1), hrepeated]
    · rintro value ⟨sizes, kraus, h, rfl⟩
      rw [bayes_score kraus (fun i => (h i).1)]
      exact hbound kraus h
  have hMarkov : IsGreatest (fidelityValues markov channel n) bound := by
    constructor
    · refine ⟨fun _ => size, repeatK, hreps, ?_⟩
      rw [markov_score_of_commute repeatK (fun i => (hreps i).1)
        (fun _ _ a b => hcomm a b), hrepeated]
    · rintro value ⟨sizes, kraus, h, rfl⟩
      exact (markov_score_le kraus (fun i => (h i).1)).trans (hbound kraus h)
  rw [hBayes.csSup_eq, hMarkov.csSup_eq]

end SixC1B
