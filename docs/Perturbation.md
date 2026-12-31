# Perturbations of a bounded Hamiltonian

For a bounded perturbation, the first-order error bound grows quadratically
with the coupling strength and elapsed time.

Import [`QM.Perturbation`](../QM/Perturbation.lean) and open its namespace.
Write $U_A(t)=e^{-itA/\hbar}$ for [`QM.Bounded.evolve`](../QM/Dynamics.lean).
We take $\hbar>0$. The complex Hilbert space can have any dimension.
Its inner product is linear in the second argument.

## First-order error bound

For self-adjoint $A,V$, a real coupling $r$ and a real time $t$, put
$d=|r|\,\|V\|\,|t|/\hbar$. The leading correction is $rF(t)$, where

$$
F(t)=-\frac{i}{\hbar}\int_0^t U_A(t-s)V U_A(s)\,ds.
$$

`linear_response` identifies $F(t)$ as the derivative in operator norm of
$r\mapsto U_{A+rV}(t)$ at $r=0$. The explicit error estimate
`linear_response_error` gives

$$
\|U_{A+rV}(t)-U_A(t)-rF(t)\|\le \tfrac12 d^2 .
$$

The estimate applies to every coupling. It is most informative when $d$
is small. For example, a small coupling alone gives no uniform guarantee
as $|t|$ increases.

The proof differentiates $U_A(t-s)U_B(s)$ in $s$. The fundamental theorem
of calculus gives `duhamel`,

$$
U_B(t)-U_A(t)=-\frac{i}{\hbar}\int_0^t U_A(t-s)(B-A)U_B(s)\,ds .
$$

This identity requires neither commutation nor self-adjointness. For
self-adjoint $A,B$, unitarity gives `evolution_bound` and `state_bound`,
with operator error at most $|t|\|B-A\|/\hbar$. Substituting that estimate
under the integral gives the factor $1/2$. Oriented integrals cover
negative time.

## A perturbation switched on and held constant

Take orthogonal unit eigenvectors $x,y$ of $A$ with energies $E_i,E_f$.
For $t\ge 0$, prepare $x$ at zero and evolve with $A+rV$ until time $t$.
The exact interaction-picture probability is

$$
P(t)=|\langle U_A(t)y,U_{A+rV}(t)x\rangle|^2.
$$

The target differs from $y$ by a phase, as in `evolve_eigenstate`.
Writing $\Delta=E_f-E_i$, the theorem `switched_sinc_error` gives

$$
\left|P(t)-r^2|\langle y,Vx\rangle|^2
  \frac{t^2}{\hbar^2}\operatorname{sinc}^2\!\left(\frac{\Delta t}{2\hbar}\right)
\right|\le d^3.
$$

Here $\operatorname{sinc}(z)=\sin(z)/z$ away from zero and
$\operatorname{sinc}(0)=1$. The equal-energy case is included.
`switched_resonant` and `switched_off_resonant` give the complex amplitudes
before squaring. The cubic estimate follows from the quadratic amplitude
error and the bound $d$ on each amplitude. Orthogonality is essential for
this argument. `switched_probability_error` also applies to orthogonal
states that are superpositions of energy eigenvectors.

The Hamiltonian is constant during the observation interval. General
time-dependent driving and a continuum limit for transition rates are
outside these statements.

## Stationary perturbations

Let $A(s)$ have an operator-norm derivative $V$ at $s=t$, with $A(t)$
self-adjoint. Assume a real energy and a vector satisfying
$A(s)u(s)=E(s)u(s)$ in a neighborhood of $t$. The vector is continuous at
$t$ with $\|u(t)\|=1$. These hypotheses make the choice of eigenpair
explicit, including at a level crossing.

* `hellmann_feynman` gives $E'(t)=\operatorname{Re}\langle u(t),Vu(t)\rangle$.
  `firstOrder_energy` specializes to $A(s)=A_0+sV$ at zero.
* `degenerate_condition` gives
  $\langle x,Vu(t)\rangle=E'(t)\langle x,u(t)\rangle$ for every
  $x$ in the $E(t)$ eigenspace. Thus the limiting vector solves the projected
  first-order eigenvalue equation.
* `mixing_coefficient` gives
  $\left.\frac{d}{ds}\langle x,u(s)\rangle\right|_{s=t}
  =\langle x,Vu(t)\rangle/(E(t)-\mu)$ when $A(t)x=\mu x$ and
  $\mu\ne E(t)$.

The proof uses the exact projected difference equation. It derives
differentiability of the energy and the off-level overlaps with no
assumption of differentiability of the full eigenvector. Existence of a
continuous eigenpair branch remains a hypothesis.

## Reading guide

The pinned *Quantum Mechanics* chapter on approximation methods gives
the [stationary coefficients](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L60-L99),
the [degenerate subspace prescription](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L198-L237)
and the [constant-coupling transition](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-10-approximation-methods.md#L451-L504).
The operator and probability error bounds above come from the integral
identity and norm inequalities in this module.
