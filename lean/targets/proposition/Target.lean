import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def wishpool_target_prop : Prop :=
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let represents := fun (channel : M →ₗ[ℂ] M) (size : ℕ) (kraus : Fin size → M) =>
    (∑ a, (kraus a).conjTranspose * kraus a) = (1 : M) ∧
      ∀ input : M, (∑ a, kraus a * input * (kraus a).conjTranspose) = channel input
  let fidelity := fun (update : M → M → M) (n : ℕ) (sizes : Fin n → ℕ)
      (kraus : (i : Fin n) → Fin (sizes i) → M) =>
    (1 / 4 : ℝ) * ∑ outcomes : (i : Fin n) → Fin (sizes i),
      Complex.normSq (Matrix.trace
        ((List.finRange n).foldl
          (fun branch i => update (kraus i (outcomes i)) branch) (1 : M)))
  let values := fun (update : M → M → M) (channel : M →ₗ[ℂ] M) (n : ℕ) =>
    { value : ℝ | ∃ (sizes : Fin n → ℕ) (kraus : (i : Fin n) → Fin (sizes i) → M),
        (∀ i, represents channel (sizes i) (kraus i)) ∧
        value = fidelity update n sizes kraus }
  let markov := fun (operator branch : M) => CFC.abs operator * branch
  let bayes := fun (operator branch : M) => CFC.abs (operator * branch)
  ∀ channel : M →ₗ[ℂ] M,
    (∃ (size : ℕ) (kraus : Fin size → M), represents channel size kraus) →
    ∀ n : ℕ, 0 < n →
      sSup (values bayes channel n) = sSup (values markov channel n)
