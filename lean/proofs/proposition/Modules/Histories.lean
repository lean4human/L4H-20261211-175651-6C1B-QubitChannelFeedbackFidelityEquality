import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixC1B

/-- The ordered branch computation on dependent outcome histories. -/
def history {S : Type*} {n : ℕ} {sizes : Fin n → ℕ}
    (schedule : (i : Fin n) → Fin (sizes i) → S → S) (initial : S)
    (outcomes : (i : Fin n) → Fin (sizes i)) : S :=
  (List.finRange n).foldl (fun branch i => schedule i (outcomes i) branch) initial

theorem history_cons {S : Type*} {n : ℕ} {sizes : Fin (n+1) → ℕ}
    (schedule : (i : Fin (n+1)) → Fin (sizes i) → S → S)
    (initial : S) (a : Fin (sizes 0)) (rest : (i : Fin n) → Fin (sizes i.succ)) :
    history schedule initial (Fin.cons a rest) =
      history (fun i => schedule i.succ) (schedule 0 a initial) rest := by
  simp [history, List.finRange_succ, List.foldl_map]

/-- Conservation under each update implies conservation across all complete histories. -/
theorem sum_history_eq {S R : Type*} [AddCommMonoid R] {n : ℕ} {sizes : Fin n → ℕ}
    (schedule : (i : Fin n) → Fin (sizes i) → S → S) (cost : S → R)
    (hstep : ∀ i branch, (∑ a, cost (schedule i a branch)) = cost branch) (initial : S) :
    (∑ outcomes : (i : Fin n) → Fin (sizes i), cost (history schedule initial outcomes)) =
      cost initial := by
  induction n generalizing initial with
  | zero =>
    let : Unique ((i : Fin 0) → Fin (sizes i)) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp [history]
  | succ n ih =>
    let e := Fin.consEquiv (fun i => Fin (sizes i))
    rw [← e.sum_comp (fun outcomes => cost (history schedule initial outcomes)),
      Fintype.sum_prod_type]
    change (∑ a, ∑ rest, cost (history schedule initial (Fin.cons a rest))) = cost initial
    simp_rw [history_cons]
    rw [show (∑ a : Fin (sizes 0), ∑ rest : (i : Fin n) → Fin (sizes i.succ),
        cost (history (fun i => schedule i.succ) (schedule 0 a initial) rest)) =
      ∑ a, cost (schedule 0 a initial) from
        Finset.sum_congr rfl fun a _ => ih (fun i => schedule i.succ)
          (fun i branch => hstep i.succ branch) (schedule 0 a initial)]
    exact hstep 0 initial

/-- The independent stage weights factor over all dependent outcomes. -/
theorem sum_prod_outcomes {R : Type*} [CommSemiring R] {n : ℕ} {sizes : Fin n → ℕ}
    (weights : (i : Fin n) → Fin (sizes i) → R) :
    (∑ outcomes : (i : Fin n) → Fin (sizes i), ∏ i : Fin n, weights i (outcomes i)) =
      ∏ i : Fin n, ∑ a, weights i a := by
  induction n with
  | zero =>
    let : Unique ((i : Fin 0) → Fin (sizes i)) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun i => Fin (sizes i))
    rw [← e.sum_comp (fun outcomes => ∏ i, weights i (outcomes i)),
      Fintype.sum_prod_type]
    change (∑ a, ∑ rest, ∏ i, weights i (Fin.cons a rest i)) = _
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
      ih (fun i => weights i.succ)]
    rw [← Finset.sum_mul]

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def markov (operator branch : M) : M := CFC.abs operator * branch

noncomputable def bayes (operator branch : M) : M := CFC.abs (operator * branch)

def gramTrace (branch : M) : ℂ := (branchᴴ * branch).trace

private theorem abs_gram (X : M) : (CFC.abs X)ᴴ * CFC.abs X = Xᴴ * X := by
  rw [(CFC.abs_nonneg X).posSemidef.isHermitian.eq]
  exact CFC.abs_mul_abs X

theorem bayes_gram (K X : M) : (bayes K X)ᴴ * bayes K X = Xᴴ * (Kᴴ * K) * X := by
  unfold bayes
  rw [abs_gram, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem markov_gram (K X : M) : (markov K X)ᴴ * markov K X = Xᴴ * (Kᴴ * K) * X := by
  unfold markov
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((CFC.abs K)ᴴ),
    abs_gram, ← Matrix.mul_assoc]

private theorem sum_gramTrace_step {size : ℕ} (K : Fin size → M) (X : M)
    (hK : (∑ a, (K a)ᴴ * K a) = 1) :
    (∑ a, (Xᴴ * ((K a)ᴴ * K a) * X).trace) = gramTrace X := by
  rw [← Matrix.trace_sum]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hK, Matrix.mul_one]
  rfl

theorem markov_terminal_trace {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (hK : ∀ i, (∑ a, (kraus i a)ᴴ * kraus i a) = 1) (initial : M) :
    (∑ outcomes : (i : Fin n) → Fin (sizes i),
      gramTrace (history (fun i a => markov (kraus i a)) initial outcomes)) =
      gramTrace initial := by
  apply sum_history_eq
  intro i branch
  simp_rw [gramTrace, markov_gram]
  exact sum_gramTrace_step (kraus i) branch (hK i)

theorem bayes_terminal_trace {n : ℕ} {sizes : Fin n → ℕ}
    (kraus : (i : Fin n) → Fin (sizes i) → M)
    (hK : ∀ i, (∑ a, (kraus i a)ᴴ * kraus i a) = 1) (initial : M) :
    (∑ outcomes : (i : Fin n) → Fin (sizes i),
      gramTrace (history (fun i a => bayes (kraus i a)) initial outcomes)) =
      gramTrace initial := by
  apply sum_history_eq
  intro i branch
  simp_rw [gramTrace, bayes_gram]
  exact sum_gramTrace_step (kraus i) branch (hK i)

@[simp] theorem gramTrace_one : gramTrace (1 : M) = 2 := by
  simp [gramTrace, Matrix.trace_one]

end SixC1B
