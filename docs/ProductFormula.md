# Approximating dynamics and repeated measurements

For a spin with $H=X+Z$ in units where $\hbar=1$, how close can a sequence of
pulses along the separate axes come to the desired evolution at $t=1$?
[The spin calculation](../QM/ProductFormula/Spin.lean) proves that ten
steps give the following guarantees.

| Pulse order within a step | Operator norm error bound | Probability error bound |
|---|---:|---:|
| $Z$ then $X$ | $1/10$ | $1/5$ |
| $X/2$ then $Z$ then $X/2$ | $1/200$ | $1/100$ |

Here $X/2$ means half the duration of an $X$ pulse. The bounds hold for
every input state and every final detector. They are upper limits on the
error. The actual value can be smaller.

## General bounds

Import [QM.ProductFormula](../QM/ProductFormula.lean). In the formulas
below $U_A(t)=\exp(-itA/\hbar)$, $s=t/n$, $t\in\mathbb R$, $n\ge1$, and
$\hbar>0$. The operators $A$ and $B$ are bounded and self-adjoint on a
complex Hilbert space of arbitrary dimension. Write $[A,B]=AB-BA$.

[Lie–Trotter splitting](../QM/ProductFormula/Trotter.lean) gives

$$
\left\|(U_A(s)U_B(s))^n-U_{A+B}(t)\right\|
\le\frac{|t|^2}{2n\hbar^2}\|[A,B]\|.
$$

If the two operators commute, one pair already gives exact agreement.
For [Strang splitting](../QM/ProductFormula/Strang.lean), let
$S(s)=U_A(s/2)U_B(s)U_A(s/2)$. Then

$$
\left\|S(s)^n-U_{A+B}(t)\right\|
\le\frac{|t|^3}{24n^2\hbar^3}
  \left(\|[A,[A,B]]\|+2\|[B,[B,A]]\|\right).
$$

In the spin example the norms of the three commutators are $2,4,4$.
The [regression examples](../tests/Predictions.lean) check those values and
the error certificate $1/200$ independently of the general formulas.

## How the cancellation works

The proof interpolates from exact evolution to the split product in a
single step, differentiates, and integrates the derivative in operator norm.
For the symmetric step let $X=-iA/(2\hbar)$, $Y=-iB/\hbar$,
$U=e^{rX}$ and $V=e^{rY}$. After removing unitary factors on both sides,
the derivative contains

$$
[U,Y]V+U[V,X].
$$

The [two commutator expansions](../QM/ProductFormula/Commutator.lean)
place $[X,Y]$ to the right of $U$ and $[Y,X]$ to the left of $V$. The
linear terms $rU[X,Y]V$ and $rU[Y,X]V$ cancel. The remainder is bounded
by the sum of the double commutator norms times $r^2/2$.
Integrating gives cubic local error. A [telescoping argument](../QM/ProductFormula/Estimate.lean)
for arbitrary contractions bounds the error after $n$ steps by $n$ times
the one-step error. No small-time cutoff is needed.

## Zeno dynamics on a subspace

Let $P$ be an orthogonal projection. Test $P$ once at preparation and again
after each evolution interval. Keep the branch on which every test succeeds.
The [Zeno estimate](../QM/ProductFormula/Zeno.lean) is

$$
K_n=(P U_A(s) P)^n,\qquad
\left\|K_n-U_{PAP}(t)P\right\|
\le \frac{\|[A,P]\|^2\,t^2}{2n\hbar^2}.
$$

The state can still evolve inside the measured subspace. A nontrivial
$PAP$ can change the final detector statistics even when leakage is zero.
This formulation includes infinite-rank $P$. For the complementary case
of an unbounded Hamiltonian and a projection onto one prepared ray, see
[the spectral survival argument](../QM/Zeno.lean).

## What an experiment can distinguish

For a detector $0\le D\le I$ and a state $\omega$, the joint probability
of success and detection after a contraction $K$ is $\omega(K^*DK)$.
[Probability.lean](../QM/ProductFormula/Probability.lean) proves

$$
|\omega(K^*DK)-\omega(L^*DL)|\le2\|K-L\|.
$$

For a density operator $\rho$, success alone has probability
$\operatorname{Tr}(K\rho K^*)$. Thus

$$
0\le \operatorname{Tr}(P\rho)-\operatorname{Tr}(K_n\rho K_n^*)
\le \frac{\|[A,P]\|^2 t^2}{n\hbar^2}.
$$

The initial state need not be supported in the subspace. These are joint
probabilities. A conditional probability would also require control of
the denominator.

## Reading

- [L. Lamata, equation (5)](https://doi.org/10.1038/srep43768) gives the
  two-term splitting in a circuit model.
- [M. Reiher et al., Appendix C](https://arxiv.org/pdf/1605.03590v2#page=12)
  discuss symmetric steps and a double-commutator expansion for energy errors.
- [P. Facchi and M. Ligabò](https://arxiv.org/abs/0911.2201) formulate the
  repeated-measurement experiment and give a finite-rank result using
  spectral cutoffs. For bounded Hamiltonians these cutoffs eventually
  stabilize. The proof here estimates the real-time product directly.

The [claim ledger](../literature/Claims.md#evolution) records the source
editions and which hypotheses are used in the formalization.
