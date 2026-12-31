# Two entangled spins and the CHSH test

Alice and Bob each choose one of two settings and record a sign. For the
state $\Phi^+$, each observer gets either sign with probability $1/2$.
With the settings below, the correlations give a Clauser-Horne-Shimony-Holt
score of $2\sqrt{2}$. The local models considered here score at most 2.

[`QM.Bell`](../QM/Bell.lean) defines the same score for local models,
quantum states and a hypothetical device that obeys the no-signalling
condition. Let $E_{ij}$ be the mean product at settings $i$ and $j$.
The definition `chsh` gives

$$
S=E_{00}+E_{01}+E_{10}-E_{11}.
$$

## The experiment

The vectors `phi` and `singlet` in $\mathbb C^2\otimes\mathbb C^2$ are

$$
|\Phi^+\rangle=\frac{|00\rangle+|11\rangle}{\sqrt 2},\qquad
|\Psi^-\rangle=\frac{|01\rangle-|10\rangle}{\sqrt 2}.
$$

`norm_phi` and `norm_singlet` give unit norm. A product vector has a coefficient
matrix of determinant zero by `product_det_zero`. Both states fail that test
for factorization, as proved by `phi_entangled` and `singlet_entangled`.

For a unit direction $a=(x,z)$ in the $xz$ plane, the observable is
$A(a)=xX+zZ$. The sign $s=\pm1$ has projector $P_s(a)=(I+sA(a))/2$.
`observable_dichotomic` proves self-adjointness and $A^2=I$.
`event_projection`, `event_complete` and `event_eigenvalue` verify the
projectors, their sum and the associated signs. The Boolean outcome label
`true` represents $+1$. For setting indices it represents $1$.

For $\Phi^+$, the Born weights in `joint_born` and `joint_eq` reduce to

$$
p(s,t\mid a,b)=\left\|(P_s(a)\otimes P_t(b))|\Phi^+\rangle\right\|^2
=\frac{1+st\,a\cdot b}{4}.
$$

These weights are nonnegative and normalized by `joint_nonneg` and
`joint_normalized`. Summing over the remote outcome yields $1/2$ on
both sides by `alice_marginal` and `bob_marginal`. Theorems
`no_signalling_to_alice` and `no_signalling_to_bob` also establish the
marginal identity for any two-qubit vector and any finite family of
remote matrices summing to the identity. The algebraic identity needs only
completeness. The probability interpretation uses effects on a normalized state.

`correlation_from_joint` identifies the average recorded product with the
observable expectation. `correlation_eq` gives $E(a,b)=a\cdot b$ for $\Phi^+$
in this plane. Writing $r=1/\sqrt2$, the settings `alice` and `bob` yield

| Alice | Bob 0, $r(Z+X)$ | Bob 1, $r(Z-X)$ |
|---|---:|---:|
| 0, $Z$ | $r$ | $r$ |
| 1, $X$ | $r$ | $-r$ |

Thus `chsh_exact` and `chsh_from_joint` give $S=2\sqrt2$, with strict
violation `chsh_violation`. For the singlet, `singlet_correlation` gives
$E(a,b)=-a\cdot b$, so `singlet_chsh` gives $S=-2\sqrt2$ at the same settings.

## Why the bounds differ

### Local models

`classicalCorrelation` integrates
$a_i(\lambda)b_j(\lambda)$ over one probability measure shared by the four
settings. The measurable responses lie in $[-1,1]$ and may be conditional
means of stochastic outputs. This assumes factorization given the source,
dependence on the local setting alone, and an unchanged source distribution.
At each $\lambda$, regrouping the score gives a bound of
$|b_0+b_1|+|b_0-b_1|\le2$. `classical_pointwise`, `classical_bound_finite`
and `classical_bound` prove the bound before and after averaging.
`no_local_model` excludes the experimental table for every such model.
The theorem concerns ideal probabilities. A finite sample requires a separate statistical test.

### Quantum models

`tsirelson_bound` proves $|S|\le2\sqrt2$ for a unit
vector and bounded self-adjoint involutions on any complex Hilbert space.
`vector_bound` uses Cauchy–Schwarz and the parallelogram identity for
$B_0v\pm B_1v$. It bounds real parts even without commutation.
For separate tensor factors `local_commute` gives commutation, and
`quantum_bound` and `chsh_optimal` show the table attains the optimum.

### No-signalling alone

`prBox` gives probability $1/2$ to each pair of
equal signs unless both settings are 1, when the two opposite pairs get
probability $1/2$ each. `pr_nonneg`, `pr_normalized`, `pr_alice_marginal`
and `pr_bob_marginal` verify the distribution and fair local marginals.
`pr_chsh` gives $S=4$, and `pr_no_quantum` rules out this table for
the Hilbert-space model just described.

## Source and conventions

The reference is chapter 5 of Quadrivium Press, *Quantum Mechanics*, at
revision `deed3d2`. The relevant passages cover the
[Bell pair](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L230-L258),
[marginalization](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L495-L533),
[CHSH and the three bounds](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L570-L670),
and the [singlet sign in Exercise 9](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-05-composite-entanglement.md#L1226-L1230).
