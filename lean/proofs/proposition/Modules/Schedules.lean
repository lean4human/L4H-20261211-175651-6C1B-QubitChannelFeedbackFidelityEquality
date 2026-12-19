import Pointwise
import Histories

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixC1B

private theorem det_history {n : ℕ} {sizes : Fin n → ℕ}
    (schedule : (i : Fin n) → Fin (sizes i) → M → M)
    (weights : (i : Fin n) → Fin (sizes i) → ℝ)
    (hstep : ∀ i a X, ‖(schedule i a X).det‖ = weights i a * ‖X.det‖)
    (initial : M) (outcomes : (i : Fin n) → Fin (sizes i)) :
    ‖(history schedule initial outcomes).det‖ =
      (∏ i, weights i (outcomes i)) * ‖initial.det‖ := by
  induction n generalizing initial with
  | zero => simp [history]
  | succ n ih =>
    rw [← Fin.cons_self_tail outcomes, history_cons,
      ih (fun i => schedule i.succ) (fun i => weights i.succ)
        (fun i => hstep i.succ)]
    rw [hstep, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Fin.tail]
    ring

private theorem det_markov (K X : M) : ‖(markov K X).det‖ = ‖K.det‖ * ‖X.det‖ := by
  rw [markov, Matrix.det_mul, norm_mul, norm_det_abs]

private theorem det_bayes (K X : M) : ‖(bayes K X).det‖ = ‖K.det‖ * ‖X.det‖ := by
  rw [bayes, norm_det_abs, Matrix.det_mul, norm_mul]

theorem det_history_markov {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M) (outcomes : (i : Fin n) → Fin (sizes i)) :
    ‖(history (fun i a => markov (kraus i a)) 1 outcomes).det‖ =
      ∏ i, ‖(kraus i (outcomes i)).det‖ := by
  simpa only [Matrix.det_one, norm_one, mul_one] using
    det_history _ _ (fun i a X => det_markov (kraus i a) X) 1 outcomes

theorem det_history_bayes {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M) (outcomes : (i : Fin n) → Fin (sizes i)) :
    ‖(history (fun i a => bayes (kraus i a)) 1 outcomes).det‖ =
      ∏ i, ‖(kraus i (outcomes i)).det‖ := by
  simpa only [Matrix.det_one, norm_one, mul_one] using
    det_history _ _ (fun i a X => det_bayes (kraus i a) X) 1 outcomes

private theorem bayes_history_nonneg {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M) (initial : M) (hi : 0 ≤ initial)
    (outcomes : (i : Fin n) → Fin (sizes i)) :
    0 ≤ history (fun i a => bayes (kraus i a)) initial outcomes := by
  induction n generalizing initial with
  | zero => simpa [history] using hi
  | succ n ih =>
    rw [← Fin.cons_self_tail outcomes, history_cons]
    exact ih (fun i => kraus i.succ) _ (CFC.abs_nonneg _) _

theorem markov_history_nonneg {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (commutes : ∀ i j a b, Commute (CFC.abs (kraus i a)) (CFC.abs (kraus j b)))
    (initial : M) (hi : 0 ≤ initial)
    (hcomm : ∀ i a, Commute (CFC.abs (kraus i a)) initial)
    (outcomes : (i : Fin n) → Fin (sizes i)) :
    0 ≤ history (fun i a => markov (kraus i a)) initial outcomes := by
  induction n generalizing initial with
  | zero => simpa [history] using hi
  | succ n ih =>
    rw [← Fin.cons_self_tail outcomes, history_cons]
    apply ih (fun i => kraus i.succ) (fun i j => commutes i.succ j.succ)
    · exact (hcomm 0 _).mul_nonneg (CFC.abs_nonneg _) hi
    · intro i a
      exact (commutes i.succ 0 a _).mul_right (hcomm i.succ a)

noncomputable def scheduleFidelity {n : ℕ} {sizes : Fin n → ℕ}
    (update : M → M → M) (kraus : (i : Fin n) → Fin (sizes i) → M) : ℝ :=
  (1 / 4 : ℝ) * ∑ outcomes : (i : Fin n) → Fin (sizes i),
    Complex.normSq (history (fun i a => update (kraus i a)) 1 outcomes).trace

noncomputable def determinantScore {size : ℕ} (kraus : Fin size → M) : ℝ :=
  ∑ a, ‖(kraus a).det‖

theorem bayes_score {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (hK : ∀ i, (∑ a, (kraus i a)ᴴ * kraus i a) = 1) :
    scheduleFidelity bayes kraus = (1 + ∏ i, determinantScore (kraus i)) / 2 := by
  unfold scheduleFidelity
  have ht := congrArg Complex.re (bayes_terminal_trace kraus hK 1)
  rw [gramTrace_one] at ht
  simp only [Complex.re_sum, gramTrace] at ht
  norm_num at ht
  simp_rw [hermitian_trace_identity _ (bayes_history_nonneg kraus 1 zero_le_one _).posSemidef]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ht]
  simp_rw [det_history_bayes]
  rw [sum_prod_outcomes (fun i a => ‖(kraus i a).det‖)]
  unfold determinantScore
  ring

theorem markov_score_le {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (hK : ∀ i, (∑ a, (kraus i a)ᴴ * kraus i a) = 1) :
    scheduleFidelity markov kraus ≤ (1 + ∏ i, determinantScore (kraus i)) / 2 := by
  unfold scheduleFidelity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => trace_bound _) (by norm_num)).trans_eq ?_
  have ht := congrArg Complex.re (markov_terminal_trace kraus hK 1)
  rw [gramTrace_one] at ht
  simp only [Complex.re_sum, gramTrace] at ht
  norm_num at ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ht]
  simp_rw [det_history_markov]
  rw [sum_prod_outcomes (fun i a => ‖(kraus i a).det‖)]
  unfold determinantScore
  ring

theorem markov_score_of_commute {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (hK : ∀ i, (∑ a, (kraus i a)ᴴ * kraus i a) = 1)
    (hc : ∀ i j a b, Commute (CFC.abs (kraus i a)) (CFC.abs (kraus j b))) :
    scheduleFidelity markov kraus = (1 + ∏ i, determinantScore (kraus i)) / 2 := by
  unfold scheduleFidelity
  have ht := congrArg Complex.re (markov_terminal_trace kraus hK 1)
  rw [gramTrace_one] at ht
  simp only [Complex.re_sum, gramTrace] at ht
  norm_num at ht
  simp_rw [hermitian_trace_identity _
    (markov_history_nonneg kraus hc 1 zero_le_one (fun _ _ => Commute.one_right _) _).posSemidef]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ht]
  simp_rw [det_history_markov]
  rw [sum_prod_outcomes (fun i a => ‖(kraus i a).det‖)]
  unfold determinantScore
  ring

end SixC1B
