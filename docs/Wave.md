# Wave mechanics on the line and in an interval

A source prepares a particle whose momentum is uniformly distributed from
zero to $p_{\max}$. At any later time, a detector covering the lower half of
that range clicks with probability $1/2$. The same state provides an example
of why the domain matters for an unbounded observable. Its momentum variance
is finite, while its second position moment at preparation diverges.

The declarations below belong to `QM.Wave`. Mass $m$, reduced Planck constant
$\hbar$, oscillator frequency $\omega$ and well length $L$ are arbitrary
positive real parameters. The models use a fixed system of units. The Born
rule and the form of each Hamiltonian are physical inputs.

## What the packet predicts

[Free wavefunctions](../QM/Wave.lean) live in $L^2(\mathbb R,dx;\mathbb C)$.
The Fourier transform uses **cycles per unit length**, with phase
$e^{-2\pi i kx}$. Hence $p(k)=2\pi\hbar k$. For $K>0$, take

$$
\widehat\psi_0(k)=K^{-1/2}\mathbf 1_{[0,K]}(k),
\qquad p_{\max}=2\pi\hbar K.
$$

[`packet`](../QM/Wave/Fourier.lean) is its inverse unitary Fourier transform.
[`fourierInv_band` and `packet_ae`](../QM/Wave/Packet.lean) evaluate the
integral and identify an almost-everywhere representative

$$
\psi_0(x)=\sqrt K\,e^{i\pi Kx}\operatorname{sinc}(\pi Kx),
\quad \operatorname{sinc}(u)=\frac{\sin u}{u},
\quad \operatorname{sinc}(0)=1.
$$

`packet_position` integrates $K\operatorname{sinc}^2(\pi Kx)$ over an
arbitrary Borel set. The following momentum predictions hold at every real time.

| Quantity | Result | Lean declaration in `FreeParticle` |
|---|---|---|
| Probability in $[p(a),p(b)]$, $0\le a\le b\le K$ | $(b-a)/K$ | `packet_interval` |
| Probability in $[0,\pi\hbar K]$ | $1/2$ | `packet_lower_half` |
| Squared norm after the corresponding projection | $1/2$ | `packet_projection_lower_half` |
| Mean momentum | $p_{\max}/2$ | `packet_mean_momentum` |
| Momentum variance | $p_{\max}^2/12$ | `packet_momentum_variance` |
| Mean energy | $p_{\max}^2/(6m)$ | `packet_mean_energy` |

[`born_second_moment_iff`](../QM/Wave/Packet.lean) identifies finiteness of
the second moment of a measurable real function $g$ under the Born measure
with $g\psi\in L^2$. For the flat band, multiplication by $x$ cancels the
decay of the sinc profile. The squared norm on successively larger intervals
grows without bound. `packet_position_second_moment` gives
$\int x^2\,d\mu_{\psi_0}=+\infty$, and
[`packet_not_mem_position`](../QM/Wave/Kinetic.lean) concludes that this
unit vector lies outside the position operator domain.

## Dynamics, observables and domains

[`frequencyFlow`](../QM/Wave/Flow.lean) multiplies by
$\exp(-itp(k)^2/(2m\hbar))$. [`propagator`](../QM/Wave/Fourier.lean) transports
this group back to position space. Unitarity and strong continuity hold for
all vectors. The derivative is a limit in Hilbert norm on the Hamiltonian
domain. `measureMomentum_propagator` conserves the entire momentum measure.

[`Operators`](../QM/Wave/Operators.lean) uses maximal multiplication operators
and unitary conjugation. Their domains are

$$
\begin{aligned}
D(X)&=\{\psi:x\psi\in L^2\},\\
D(P)&=\{\psi:p\widehat\psi\in L^2\},\\
D(H)&=\{\psi:p^2\widehat\psi\in L^2\}.
\end{aligned}
$$

`position_selfAdjoint`, `FreeParticle.momentumOperator_selfAdjoint` and the
self-adjointness field of `FreeParticle.hamiltonian` give the three operator
certificates. `propagator_mem_domain` and `schrodinger` give domain invariance
and $i\hbar\,dU(t)\psi/dt=H U(t)\psi$.

[`Kinetic`](../QM/Wave/Kinetic.lean) identifies $D(H)$ with the vectors
$\psi\in D(P)$ satisfying $P\psi\in D(P)$, proves $H=P^2/(2m)$ there, and
recovers $-\hbar^2\psi''/(2m)$ for Schwartz representatives.

[WeakDerivative](../QM/Wave/WeakDerivative.lean) proves converses on the
entire line. For arbitrary $\psi,\chi\in L^2$ and $A=P$ or $H$, the pair
$(\psi,\chi)$ lies in the graph precisely when

$$
\int \overline{Af(x)}\,\psi(x)\,dx=\int\overline{f(x)}\,\chi(x)\,dx
$$

for every Schwartz function $f$, using $Pf=-i\hbar f'$ and
$Hf=-\hbar^2 f''/(2m)$ in these tests. The converse uses compactly
supported tests in frequency space to recover the multiplier equality
almost everywhere. See `momentum_graph_iff_distributional` and
`kinetic_graph_iff_distributional`.

[TranslationDerivative](../QM/Wave/TranslationDerivative.lean) uses
signed interval indicators to identify the derivative of spatial shifts
$x\mapsto \psi(\cdot+x)$ in Hilbert norm. The derivative at zero is $v$
exactly when $\psi$ has a representative
$f(x)=c+\int_0^x v(y)\,dy$. Thus
[MomentumRegularity](../QM/Wave/MomentumRegularity.lean) identifies
$D(P)$ with classes admitting a locally absolutely continuous representative
whose derivative belongs to $L^2$. On this domain `momentum_graph_iff_regular`
gives $P\psi=-i\hbar f'$ almost everywhere.

[`Uncertainty`](../QM/Wave/Uncertainty.lean) gives the general
Robertson–Schrödinger inequality using only the common domain of two
symmetric operators. For Schwartz states, `canonical_commutation` proves
$XP\psi-PX\psi=i\hbar\psi$ with both compositions justified.

[`WeakCCR`](../QM/Wave/WeakCCR.lean) goes further by differentiating the
translation identity in a scalar inner product. For every state
$\psi\in D(X)\cap D(P)$, `weak_canonical_commutation` gives

$$
\langle X\psi,P\psi\rangle-\langle P\psi,X\psi\rangle
=i\hbar\|\psi\|^2.
$$

Neither $XP\psi$ nor $PX\psi$ needs to exist. For a unit vector in this
intersection, `full_uncertainty` and `heisenberg_full` yield

$$
\operatorname{Var}(X)\operatorname{Var}(P)
\ge \operatorname{Cov}(X,P)^2 + (\hbar/2)^2,\qquad
\Delta X\,\Delta P\ge\hbar/2.
$$

[`Gaussian`](../QM/Wave/Gaussian.lean) constructs a normalized state
attaining equality for any prescribed position width $\sigma>0$. It is
the oscillator ground state with $\omega=\hbar/(2m\sigma^2)$.
`gaussian_ae` gives its position representative proportional to
$e^{-x^2/(4\sigma^2)}$. The coordinate and momentum operators both map
the ground state into the first excited eigenspace. Orthogonality gives
zero means, and `gaussian_position_sd` and `gaussian_momentum_sd` give
$\Delta X=\sigma$ and $\Delta P=\hbar/(2\sigma)$.

[`Window`](../QM/Wave/Window.lean) constructs measurable position windows.
[`Detection`](../QM/Wave/Detection.lean) transports these windows to
momentum detectors. They are orthogonal projections
and are countably additive on disjoint Borel sets after application to
each state. For windows $[-n,n]$, `centeredWindow_strong` gives convergence
to the identity on each fixed state. `centeredWindow_gap` gives an operator
norm distance at least one for every $n$, witnessed by a unit vector
supported in $[n+1,n+2]$.

## Uncertainty for all normalized wavefunctions

[`MomentUncertainty`](../QM/Wave/MomentUncertainty.lean) formulates the
bound entirely in terms of the position and momentum distributions.
For a probability measure $\mu$, define

$$
Q_\mu(c)=\int (u-c)^2\,d\mu(u), \qquad
V(\mu)=\inf_{c\in\mathbb R} Q_\mu(c).
$$

Both values are extended nonnegative reals. `position_mean` and
`momentum_mean` identify the two means with the corresponding operator
expectations when the state belongs to the respective domain.
`variance_bias` shows that the mean minimizes $Q_\mu$ there and
`position_variance` and `momentum_variance` identify $V$ with the
operator variance. Outside that domain $Q_\mu(c)=+\infty$ for every $c$.

For every normalized $\psi\in L^2(\mathbb R)$, `heisenberg_born` and
`heisenberg_variance` establish

$$
Q_{\mu_X}(a) Q_{\mu_P}(b)\;\ge\;(\hbar/2)^2,\qquad
V(\mu_X)V(\mu_P)\;\ge\;(\hbar/2)^2.
$$

Here $a,b$ are arbitrary real numbers. The proof rules out zero quadratic
moments by the absence of normalizable position or momentum eigenvectors.
This matters when one factor is infinite. `gaussian_heisenberg_variance`
exhibits equality for every positive Gaussian width.

## Free propagation, spreading and two-time uncertainty

[FreeEnergy](../QM/Wave/FreeEnergy.lean) identifies the energy measure
as the pushforward of the momentum law under $q\mapsto q^2/(2m)$.
By `integrable_energy_iff` the first moment is finite precisely on
$D(P)$, where it equals $\|P\psi\|^2/(2m)$. A finite fourth moment of
momentum characterizes $D(H)$ by `mem_hamiltonian_iff_momentum_fourth`.

[FreeDynamics](../QM/Wave/FreeDynamics.lean) differentiates the
[Weyl relation](Weyl.md) to obtain, on $D(X)\cap D(P)$,

$$
XU(t)\psi=U(t)(X\psi+(t/m)P\psi),\qquad
PU(t)\psi=U(t)P\psi .
$$

`position_propagator_graph` and `momentum_propagator_graph` include
the required domain membership. The momentum identity alone needs only
$D(P)$. For a normalized state in the common domain, `FreeParticle.ehrenfest`
gives $d\langle X\rangle/dt=\langle P\rangle/m$ and
$d\langle P\rangle/dt=0$. With $C$ the initial real symmetrized covariance,
`distributionVariance_propagator` gives

$$
V(X_t)=V(X_0)+2(t/m)C+(t/m)^2 V(P_0).
$$

Here $X_t$ means a position readout on the freely evolved state.
For distinct $s,t$, finiteness of both $V(X_s)$ and $V(X_t)$ is
equivalent to membership of the initial state in $D(X)\cap D(P)$.
The converse in `two_position_variances_iff` uses two boosts, one conjugated
by free evolution. Their product acts as a translation up to phase, so the
two position derivatives recover the momentum domain.

For **every** normalized state the sharp bound `two_time_uncertainty` is

$$
V(X_s)V(X_t)\ge \left(\frac{\hbar(t-s)}{2m}\right)^2 .
$$

These laws describe two ensembles prepared identically and measured at
different times. There is no intermediate measurement or collapse.

### Exact moving Gaussian

[GaussianEvolution](../QM/Wave/GaussianEvolution.lean) starts from the
minimum-uncertainty Gaussian of standard deviation $\sigma>0$, displaced
by the symmetric Weyl operator $W(a,p)$. Set $a_t=a+tp/m$,
$z_t=4\pi\sigma^2+2\pi i\hbar t/m$ and
$A_\sigma=(2\pi\sigma^2)^{-1/4}$. The almost-everywhere representative
in `movingGaussian_ae` is

$$
\psi_t(x)=
  e^{ip(x-a_t/2)/\hbar}
  \frac{A_\sigma\sqrt{4\pi\sigma^2}}{\sqrt{z_t}}
  \exp\left(-\frac{\pi(x-a_t)^2}{z_t}\right).
$$

The square root is principal. Its argument lies in the open right half-plane.
The calculation evaluates both the forward and inverse Fourier integrals,
with the absolute phase fixed by the specified initial Weyl displacement.

[GaussianLaw](../QM/Wave/GaussianLaw.lean) proves the complete Borel
measurement laws using Mathlib's `ProbabilityTheory.gaussianReal`. The
second parameter of $\mathcal N$ below denotes variance.

| Measurement | Distribution | Declaration |
|---|---|---|
| Position | $\mathcal N(a_t,\sigma^2+(\hbar t/(2m\sigma))^2)$ | `movingGaussian_position_law` |
| Momentum | $\mathcal N(p,(\hbar/(2\sigma))^2)$ | `movingGaussian_momentum_law` |
| Energy | Law of $q^2/(2m)$ for this normal momentum $q$ | `movingGaussian_energy_law` |

`distributionVariance_eq_evariance` verifies agreement with Mathlib's
extended variance for every probability measure on the line.
`movingGaussian_energy_mean` gives $(p^2+(\hbar/(2\sigma))^2)/(2m)$.
Finite fourth momentum moment supplies the Hamiltonian domain and
`movingGaussian_solution` gives a strong Schrödinger solution.

For $s\ne t$, prepare a packet whose minimum variance
$\sigma^2=\hbar|t-s|/(4m)$ occurs at time $(s+t)/2$. The two position
variances are then both $2\sigma^2$. `focusingPacket_saturates` and
`two_time_uncertainty_sharp` show that this attains the lower bound.

## Bound states

[`EnergyBasis`](../QM/Wave/EnergyBasis.lean) starts with a Hilbert basis
$e_n$ and real levels $E_n$. On finite sums it sends $e_n$ to $E_n e_n$.
`core_essentiallySelfAdjoint` and `unique_extension` make the graph closure
the unique self-adjoint extension. `mem_domain_iff` identifies its domain by

$$
\sum_n |E_n\langle e_n,\psi\rangle|^2 < \infty .
$$

`probability_normalized` and `mean_energy` identify the normalized mode
weights and energy expectation. Repeated levels correspond to distinct
modes belonging to the same eigenspace.

[`EnergyDynamics`](../QM/Wave/EnergyDynamics.lean) verifies the spectral
measure and evolution in the full space. For $c_n=\langle e_n,\psi\rangle$,
`diagonalMeasure_eq_sum` and `evolve_hasSum` give

$$
\mu_\psi=\sum_n |c_n|^2\delta_{E_n},\qquad
U(t)\psi=\sum_n e^{-it E_n/\hbar}c_ne_n.
$$

The second sum converges in Hilbert norm. For a Borel set $S$,
`event_coefficient` retains exactly those coefficients with $E_n\in S$,
and `event_hasSum` adds their squared moduli. In particular the probability
of a degenerate level includes every mode of that energy.
`boundedFunction_coefficient` gives the diagonal action for arbitrary bounded
Borel functions. The survival amplitude in `survival_amplitude` is
$\sum_n |c_n|^2 e^{-it E_n/\hbar}$. These statements allow arbitrary index
sets and vectors outside the Hamiltonian domain.

| System | Energy, $n=0,1,\ldots$ | Main results |
|---|---|---|
| [Oscillator](../QM/Wave/Oscillator.lean) | $(n+\tfrac12)\hbar\omega$ | `Oscillator.core_differential`, `eigenspace_simple`, `energy_gap`, `zero_point_bound` |
| [Infinite well](../QM/Wave/Well.lean) | $\hbar^2\pi^2(n+1)^2/(2mL^2)$ | `Well.complete`, `hamiltonian_differential`, `eigenspace_simple`, `ground_energy_bound` |

[`Plancherel`](../QM/Wave/Plancherel.lean) connects the integral transform
on $L^1\cap L^2$ to the L² isometry by testing against smooth functions of
compact support. Its norm identity supplies the analytic premise in
[Physlib's Hermite completeness theorem](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/Physlib/QuantumMechanics/HarmonicOscillator/OneDimension/Completeness.lean).
Physlib's [reference constant](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/Physlib/QuantumMechanics/PlanckConstant.lean)
is fixed numerically. `Oscillator.reference` takes
$m_{\rm ref}=m\hbar_{\rm ref}/\hbar$. `length_sq` and `differential_scale`
verify the oscillator length and the exact scale factor
$H=(\hbar/\hbar_{\rm ref})H_{\rm ref}$ for the differential expression.

### Three descriptions of the oscillator domain

[HermiteModes](../QM/Wave/HermiteModes.lean) proves the neighboring-mode
formulas for $X$ and $P$. [OscillatorForm](../QM/Wave/OscillatorForm.lean)
sums them in Hilbert norm with their operator images. For arbitrary $\psi$,
the following conditions are equivalent by `integrable_energy_iff`
and `ladder_domain_iff`.

- The spectral measure $\mu_\psi$ has finite first moment.
- $\psi \in D(X)\cap D(P)$.
- The Hermite coefficients lie in the common domain of the raising and
  lowering operators, equivalently $\sum_n n |c_n|^2 < \infty$.

On this form domain, `energy_integral` gives

$$
\int E\,d\mu_\psi(E)
=\frac{\|P\psi\|^2}{2m}+\frac{m\omega^2}{2}\|X\psi\|^2.
$$

[OscillatorDomain](../QM/Wave/OscillatorDomain.lean) proves both directions
of the stronger operator-domain criterion `domain_iff_squares`,

$$
D(H) = D(P^2)\cap D(X^2),\qquad
H\psi=\frac{P^2\psi}{2m}+\frac{m\omega^2}{2}X^2\psi.
$$

Both $XP\psi$ and $PX\psi$ also exist on $D(H)$. For $\psi$ in the form
domain, `graph_iff_weak` says that $H\psi=\chi$ exactly when
$\langle\chi,\phi\rangle$ equals the corresponding sesquilinear form
for every test vector $\phi\in D(X)\cap D(P)$.

[OscillatorDifferential](../QM/Wave/OscillatorDifferential.lean) gives a
distributional test with **no regularity assumption** on $\psi,\chi\in L^2$.
By `graph_iff_distributional`, $H\psi=\chi$ exactly when for every
Schwartz function $f$,

$$
\int_{\mathbb R}\overline{\left(-\frac{\hbar^2}{2m}f''(x)
      +\frac{m\omega^2}{2}x^2 f(x)\right)}\psi(x)\,dx
=\int_{\mathbb R}\overline{f(x)}\chi(x)\,dx.
$$

The test integrals are absolutely convergent. The proof shows all Hermite
modes are Schwartz and recovers the weighted Hermite coefficients of the
unknown state. Existence of such a $\chi$ already forces both second-order
terms to be square-integrable.

### A state with finite mean and infinite energy variance

[OscillatorTail](../QM/Wave/OscillatorTail.lean) constructs a normalized
state `Oscillator.tail` with measured probabilities
$\mu_\psi(\{E_n\})=C/(n+1)^3$. The normalization constant $C$ is the
reciprocal squared norm of the unnormalized Hermite series.
`tail_mean_finite` and `tail_variance_infinite` show that
this vector is in the form domain and outside $D(H)$. Its orbit revives as
a ray every $2\pi/\omega$ yet has no strong derivative at any time
(`tail_nowhere_differentiable`).

### Infinite well

The well uses Lebesgue measure restricted to $(0,L]$. Removing either
endpoint has no effect on the L² norm. Odd extension to $[-L,L]$ and
interval Parseval prove completeness of the normalized sine modes.
[`Well.dirichlet`](../QM/Wave/Dirichlet.lean) selects a continuously
differentiable representative of each vector in the closed Hamiltonian
domain, with both endpoint values zero.

[`DirichletGraph`](../QM/Wave/DirichletGraph.lean) identifies the full
Hamiltonian graph in terms of ordinary derivatives and integrals.
`Well.graph_iff_differential_pair` says $H\psi=\chi$ exactly when $\psi$
has a $C^1$ representative $f$ with $f(0)=f(L)=0$ and

$$
-\frac{\hbar^2}{2m}\big(f'(x)-f'(0)\big)
    =\int_0^x \chi(y)\,dy,\qquad 0\le x\le L .
$$

The right side depends only on the $L^2$ class of $\chi$. For the forward
direction, `representative_deriv_hasSum` gives the differentiated sine
series. Pairing the expansion of $\chi$ with the indicator of $(0,x]$
gives the integral. The converse uses the positive ground energy, which
puts zero in the resolvent, and uniqueness of the two-point boundary problem.
`domain_iff_differential_pair` quantifies over $\chi$ to recover the domain
without referring to Fourier coefficients.

[`DirichletRegularity`](../QM/Wave/DirichletRegularity.lean) proves the
equivalent pointwise formulation. By `Well.domain_iff_regular`, the class
$\psi$ belongs to the domain precisely when it has a $C^1$ representative
$f$ vanishing at both endpoints, with $f'$ absolutely continuous on $[0,L]$
and $f''\in L^2(0,L)$. The Lean representative extends to the real line.
`Well.graph_iff_regular` further identifies the image as
$-\hbar^2f''/(2m)$ almost everywhere. Lebesgue differentiation gives the
forward implication. Absolute continuity gives the integral identity back
from the almost-everywhere second derivative.

## Position measurements and revivals

[`Revival`](../QM/Wave/Revival.lean) gives exact operator identities on
the whole space. Let $R\psi(x)=\psi(L-x)$ in the well and
$P\psi(x)=\psi(-x)$ for the oscillator. Both are unitary involutions.

| System | Time $T$ | $U(T/2)\psi$ | $U(T)\psi$ |
|---|---|---|---|
| Infinite well | $4mL^2/(\pi\hbar)$ | $-R\psi$ | $\psi$ |
| Oscillator | $2\pi/\omega$ | $-iP\psi$ | $-\psi$ |

`half_revival` and `revival` in the respective namespaces establish these
formulas with the correct phases. `Oscillator.two_periods` gives exact return
after two periods. `half_revival_position` in each namespace pushes the
initial position measure forward by reflection. It covers arbitrary Borel
detector regions. For a unit vector, `coordinateMeasure_probability` verifies
that the position measure relative to the chosen base measure has mass one.

At $T/4$ the well gives a superposition of the original and reflected waves.
`Well.quarter_revival` and `Well.quarter_density` give

$$
\begin{aligned}
U(T/4)\psi &= \tfrac{1-i}{2}\psi-\tfrac{1+i}{2}R\psi,\\
|U(T/4)\psi(x)|^2 &=
\tfrac12\big(|\psi(x)|^2+|\psi(L-x)|^2\big)
+\operatorname{Im}\big(\overline{\psi(x)}\,\psi(L-x)\big).
\end{aligned}
$$

The density identity holds almost everywhere. `Well.quarter_left_half`
shows that every normalized state initially confined to the left half
has probability $1/2$ of being found there at $T/4$.

### Oscillator as a Fourier transformer

[`FourierRevival`](../QM/Wave/FourierRevival.lean) starts with boosted
Gaussian ground states. Their linear span is dense by
`Oscillator.boosted_ground_complete`. The proof applies Plancherel to the
product of the ground state and the conjugate of a candidate orthogonal
vector. [Coherent-state evolution](../QM/Coherent/Displacement.lean) and
the Weyl multiplication law then yield `Oscillator.evolve_displacement`.
For any input vector, $U(t)D(a,p)=D(a_t,p_t)U(t)$, where

$$
\begin{aligned}
a_t &= a\cos(\omega t)+\frac{p}{m\omega}\sin(\omega t),\\
p_t &= p\cos(\omega t)-m\omega a\sin(\omega t).
\end{aligned}
$$

The same module proves two quarter-period predictions for every Borel
set by comparing characteristic functions. `quarter_position` gives the
initial momentum law pushed forward by $p\mapsto p/(m\omega)$, and
`quarter_momentum` gives the initial position law pushed forward by
$x\mapsto -m\omega x$. No finite moment assumption enters either proof.

[`FourierKernel`](../QM/Wave/FourierKernel.lean) determines the wavefunction
including the phase. With $T=2\pi/\omega$ and
$\kappa=m\omega/(2\pi\hbar)$, `Oscillator.quarter_fourier` gives

$$
(U(T/4)\psi)(x)=e^{-i\pi/4}\sqrt{\kappa}\,\widehat\psi(\kappa x)
\quad\text{almost everywhere}.
$$

Here $\widehat\psi$ is the unitary $L^2$ transform with cyclic frequency.
The phase follows from the energy $\hbar\omega/2$ of the ground state. A
constant shift of the Hamiltonian would change the phase. For
$\psi\in L^1\cap L^2$, `Oscillator.quarter_kernel` replaces
$\widehat\psi(\kappa x)$ by
$\int_{\mathbb R}e^{-im\omega xy/\hbar}\psi(y)\,dy$.
The extension to all $L^2$ uses subsequences converging almost everywhere
and the fact that the nonzero scaling preserves null sets.

### Unbounded position and momentum in the Heisenberg picture

[`OscillatorDynamics`](../QM/Wave/OscillatorDynamics.lean) takes a strong
derivative of the Weyl operations at zero. For $\psi\in D(X)\cap D(P)$,
`common_domain_iff` proves invariance in both time directions.
`position_evolution_graph` and `momentum_evolution_graph` prove

$$
\begin{aligned}
XU(t)\psi&=U(t)\left(\cos(\omega t)X\psi+
   \frac{\sin(\omega t)}{m\omega}P\psi\right),\\
PU(t)\psi&=U(t)\left(\cos(\omega t)P\psi-
   m\omega\sin(\omega t)X\psi\right).
\end{aligned}
$$

For a unit vector in the same domain, the measured means follow the same
rotation. `Oscillator.ehrenfest` differentiates the position and momentum
integrals under their Born measures and obtains
$d\langle X\rangle/dt=\langle P\rangle/m$ and
$d\langle P\rangle/dt=-m\omega^2\langle X\rangle$.
No domain assumption on $XP$, $PX$ or the Hamiltonian is needed.

## Spectra

[`ContinuousSpectrum`](../QM/Wave/ContinuousSpectrum.lean) and
[`Spectrum`](../QM/Wave/Spectrum.lean) compute the operator spectra as
subsets of $\mathbb C$, with real values embedded by `Complex.ofReal`.

| Operator | Spectrum | Point spectrum |
|---|---|---|
| Position and momentum on the line | $\mathbb R$ | Empty |
| Free kinetic energy | $[0,\infty)$ | Empty |
| Oscillator and Dirichlet well | Respective levels above | All of those levels |

The free observables have null level sets in their multiplication
representations. Their entire spectra are continuous in the operator
sense. `EnergyBasis.spectrum_eq_closure` includes all finite limit points
of a general set of levels. The two bound-state examples have levels
tending to infinity, so their ranges are already closed.

## Agreement with abstract spectral theory

[`SpectralBridge`](../QM/Wave/SpectralBridge.lean) verifies the link to
[`QM.Spectral`](../QM/Spectral.lean) for every continuous real function $g$.
For the maximal multiplication operator $M_g$, the scalar spectral measure
in $\psi$ is $g_*(|\psi|^2\,dx)$. The proof identifies the characteristic
function by solving the evolution equation on the domain and extending
the bounded evolution operators by density. Polarization gives
$f(M_g)=M_{f\circ g}$ for bounded Borel functions $f$.

| Observable | Outcome measure | Detector operator | Exponential group |
|---|---|---|---|
| $X$ | `position_measure` | `position_event` | `position_evolve` gives $B(-t)$ |
| $P$ | `momentum_measure` | `momentum_event` | `momentum_evolve` gives $T(t)$ |
| $H$ | `hamiltonian_measure` | `hamiltonian_event` | `hamiltonian_evolve` gives the free propagator |

The three group equalities use $\exp(-itA/\hbar)$ and hold on all of
$L^2$. Differentiability at any one parameter value characterizes each
generator domain. See `position_domain_iff_boost`,
`momentum_domain_iff_translation` and `hamiltonian_domain_iff_propagator`.
The [Weyl chapter](Weyl.md) gives the definitions of $T$ and $B$.

[SpectralVariance](../QM/Wave/SpectralVariance.lean) extends the
variance criterion to any self-adjoint operator $A$. For $\psi \in D(A)$,
the second moment of its spectral measure about any $a\in\mathbb R$ is
$\|(A-a)\psi\|^2$. For a unit vector the infimum over $a$ agrees with
the operator variance. Outside $D(A)$ every such shifted moment is
infinite. Thus `spectral_variance_differentiable_iff` identifies
finite variance with strong differentiability of the orbit generated by
$A$ at any chosen time.

## Reading and conventions

- Madsen and Krause give the [free-particle Fourier evolution](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2409-L2446)
  using angular wave number $p/\hbar$. In this project that quantity is $2\pi k$.
  Their [slit transform](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part3.tex#L96-L110)
  starts with a centered position interval. The example above starts with
  a frequency interval displaced from zero, which produces the phase.
- The [uncertainty relation](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part2.tex#L2312-L2350)
  and [Robertson bound](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L581-L588)
  give the physical comparison.
- The [infinite well](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L84-L116)
  and [oscillator](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L562-L634)
  sections give the usual analytic derivations. Index $n=0$ here denotes
  the lowest level of each system.
