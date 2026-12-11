# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equality of Bayesian and Markovian feedback fidelities for qubit channels

## Original statement

    For an outcome sequence $(x_1,\ldots,x_n)$ of a schedule $K$, define the Markovian and Bayesian branch operators by
    
    $$
    M_0=B_0=I_2,\qquad
    M_i=|K^{(i)}_{x_i}|M_{i-1},\qquad
    B_i=|K^{(i)}_{x_i}B_{i-1}|\quad(1\le i\le n).
    $$
    
    Markovian feedback corrects the current Kraus operator at each step. Bayesian feedback corrects the accumulated branch, using the outcomes up to that step. The entanglement fidelities are
    
    $$
    f_{\mathrm M}(K)=\frac14\sum_{(x_1,\ldots,x_n)\in X_1\times\cdots\times X_n}
      |\operatorname{tr} M_n|^2,\qquad
    f_{\mathrm B}(K)=\frac14\sum_{(x_1,\ldots,x_n)\in X_1\times\cdots\times X_n}
      |\operatorname{tr} B_n|^2.
    $$
    
    Each optimal fidelity is the supremum over the finite Kraus schedules of the given channel.
    
    $$
    F_n=\sup_K f_{\mathrm M}(K),\qquad F'_n=\sup_K f_{\mathrm B}(K).
    $$
    
    Conjecture. For every qubit channel $T$ and every integer $n\ge 1$, one has $F'_n=F_n$.

## Source or original work

    Milajiguli Rexiti, Samad Khabbazi Oskouei and Stefano Mancini. On the effectiveness of Bayesian discrete feedback for quantum information reclaiming. Quantum Information Processing, volume 23, article 258, 2024. DOI 10.1007/s11128-024-04467-x. First arXiv version, Section Three, printed page eight, Conjecture Nine.

## Definitions and assumptions

    Let $T\colon M_2(\mathbb C)\to M_2(\mathbb C)$ be a completely positive trace-preserving linear map and let $n\ge 1$ be an integer. A schedule $K$ chooses, at each use $i=1,\dots,n$ of the same channel, one finite Kraus family $K^{(i)}=(K^{(i)}_x)_{x\in X_i}$ satisfying
    $$
    T(A)=\sum_{x\in X_i}K^{(i)}_x A(K^{(i)}_x)^\dagger\quad(A\in M_2(\mathbb C)),
    \qquad
    \sum_{x\in X_i}(K^{(i)}_x)^\dagger K^{(i)}_x=I_2.
    $$
    The family at a given step is fixed for that step and may vary with the step. Write $|A|=\sqrt{A^\dagger A}$ for the positive semidefinite square root, where $A^\dagger$ is the adjoint.
