# A rotating spin and its geometric phase

A spin prepared in the lower energy level can return to the same ray
with a minus sign after one circuit. This guide follows the sign through
the exact dynamics, the slow limit, and a balanced interferometer.

Import [`QM.Adiabatic`](../QM/Adiabatic.lean). All theorem names below
are relative to that namespace. `rotating_spin` bundles the spectrum,
unitarity, scaled Schrödinger equation, and both adiabatic error bounds.
The proof covers this specific two-level path. The general adiabatic
theorem for arbitrary gapped Hamiltonians remains outside its scope.

## What evolves

Let $\hbar>0$, $\omega>0$ and let $\Omega$ be the signed rotation rate.
The Pauli convention is $R_A(\alpha)=\cos(\alpha/2)I-i\sin(\alpha/2)A$.
With $R(t)=R_X(\Omega t)$, the [Hamiltonian](../QM/Adiabatic/Frame.lean) is

$$
H(t)=\frac{\hbar\omega}{2}R(t)ZR(t)^\dagger
=\frac{\hbar\omega}{2}\bigl(\cos(\Omega t)Z-\sin(\Omega t)Y\bigr).
$$

The initial ground ket is $|\downarrow\rangle$.
[`direction_components`](../QM/Adiabatic/Path.lean) fixes the orientation.
`hamiltonian_contDiff` and `ground_contDiff` give every finite order of
smoothness. [`instantaneous_spectrum` and `spectral_gap`](../QM/Adiabatic/Spectrum.lean)
give the two energies $\pm\hbar\omega/2$ and constant gap $\hbar\omega$.
The ground projector is $P(t)=R(t)(I-Z)R(t)^\dagger/2$.

In the rotating frame the Hamiltonian becomes $\hbar(\omega Z-\Omega X)/2$.
Writing $\nu=\sqrt{\Omega^2+\omega^2}$ gives

$$
U(t)=R(t)R_{(-\Omega X+\omega Z)/\nu}(\nu t).
$$

[`propagator_hasDerivAt`](../QM/Adiabatic/Propagator.lean) proves the
operator differential equation. `propagator_zero` and `propagator_unitary`
give the initial condition and unitarity. `existsUnique_solution`
applies to every initial vector. Its [uniqueness argument](../QM/Adiabatic/Evolution.lean)
uses norm conservation for differences of strong solutions and works for
pointwise self-adjoint bounded Hamiltonians on a complex Hilbert space.

## Excitation in a finite run

For any unit vector $v$ in the initial lower level, write
$P_U(t)=U(t)P(0)U(t)^\dagger$. [`excitation_exact` and
`excitation_eq_error_sq`](../QM/Adiabatic/Transition.lean) give

$$
p(t)=\|(I-P(t))U(t)v\|^2
=\|P_U(t)-P(t)\|^2
=\frac{\Omega^2}{\nu^2}\sin^2\!\left(\frac{\nu t}{2}\right).
$$

Equality with the squared operator norm follows from the exact
`error_times_propagator` identity in this model.
[`transition_expectation`](../QM/Adiabatic/Measurement.lean) identifies
the Born weight with the expectation of the upper projector.
`energy_expectation` gives $\hbar\omega(2p-1)/2$ as the energy mean.
`reverse_transition_exact` covers a preparation in the upper level.

To compare different runtimes along the same path, fix the total angle
$\theta$, set $\Omega=\theta/\tau$ and measure at $t=\tau s$ with $\tau>0$.
[`scaled_schrodinger`](../QM/Adiabatic/Scaled.lean) keeps the factor
$\tau$ multiplying the instantaneous Hamiltonian in scaled time.
For $D=\sqrt{\theta^2+(\omega\tau)^2}$, the exact law and bounds are

$$
p_\tau(s)=\frac{\theta^2}{D^2}\sin^2(Ds/2)
\le \frac{\theta^2}{\omega^2\tau^2},
\qquad
\|P_U(\tau s)-P(\tau s)\|\le\frac{|\theta|}{\omega\tau}.
$$

[`uniform_excitation_isBigO` and `uniform_projection_isBigO`](../QM/Adiabatic/Uniform.lean)
are uniform in all real $s$. [`peak_attained` and `worstCase_limit`](../QM/Adiabatic/Sharpness.lean)
give the maximum $\theta^2/D^2$ on $0\le s\le1$ once $\tau\omega\ge\pi$.
Multiplying this maximum by $\tau^2$ gives the limit $(\theta/\omega)^2$.

The final error need not decrease with runtime. For a half turn,
[`flip_ket`](../QM/Adiabatic/Inversion.lean) gives
$U(\tau)|\downarrow\rangle=i|\uparrow\rangle$ at
$\tau=\sqrt{3}\pi/\omega$. At the longer runtime
$\sqrt{8}\pi/\omega$ the probability of still seeing spin down is $1/9$.
`finalError_not_antitone` formalizes this distinction.

## Parallel transport, control, and the observable sign

[`projection_off_diagonal`](../QM/Adiabatic/Connection.lean) follows
from $P^2=P$ in a real normed algebra. The unique off-diagonal generator
with $[G,P]=\dot P$ is $G=[\dot P,P]$. For this great circle,
[`connection_ground` and `parallel_hasDerivAt`](../QM/Adiabatic/Parallel.lean)
give $G=-i\Omega X/2$ and $\dot R=GR$.

A [horizontal lift](../QM/Adiabatic/Horizontal.lean) satisfies
$P\psi=\psi$ and $P\dot\psi=0$. `Horizontal.unique` proves uniqueness
from one initial value. [`berry_holonomy`](../QM/Adiabatic/Holonomy.lean)
gives $P(t)=P(0)$ and $\langle\psi(0),\psi(t)\rangle=-1$ for any
normalized horizontal lift with $\Omega t=2\pi$. After $4\pi$ the ket
returns exactly by `horizontal_double_cycle`.

The [counterdiabatic Hamiltonian](../QM/Adiabatic/Counterdiabatic.lean)
and its evolution are

$$
H_A=H+i\hbar[\dot P,P]=H+\hbar\Omega X/2,\qquad
U_A(t)=R(t)R_Z(\omega t).
$$

`assisted_hasDerivAt`, `assisted_unique` and `assisted_intertwines`
give the equation, uniqueness and $U_A(t)P(0)=P(t)U_A(t)$.
`transitionless` shows zero excitation relative to the original $H(t)$
at any rotation speed. `correction_norm` gives the required control
strength $\hbar|\Omega|/2$.

For the original drive, [`run_comparison_bound`](../QM/Adiabatic/Comparison.lean)
controls both spin components and their phases throughout $0\le s\le1$,

$$
\|U(\tau s)-U_A(\tau s)\|\le
\frac{|\theta|+\theta^2/4}{\omega\tau}.
$$

The proof uses the [distance between spin rotations](../QM/Adiabatic/RotationBounds.lean).
Subtracting the lower level's dynamical phase means multiplying the ket
by $e^{-i\omega t/2}$. For $\theta=2\pi$, [`berry_limit`](../QM/Adiabatic/Berry.lean)
gives $e^{-i\omega\tau/2}U(\tau)v\to-v$ as $\tau\to\infty$.

An isolated ket's overall sign leaves its measurement weights unchanged.
For a reference arm $v$ and a phase-compensated arm $w$, a balanced
split and recombination give output weights $\|v\pm w\|^2/4$.
[`ports_normalized` and `adiabatic_interference`](../QM/Adiabatic/Interference.lean)
show that these sum to one and tend to $(0,1)$ for a full turn.
The equal-arm values are $(1,0)$. This calculation assumes ideal
recombination and compensation of the dynamical phase.

## Sources and scope

* S. Jansen, M.-B. Ruskai and R. Seiler,
  [*Bounds for the adiabatic approximation with applications to quantum computation*](https://arxiv.org/pdf/quant-ph/0603175v3#page=3),
  pp. 3–5, Eq. (5), Theorem 1, and §III.A, Lemma 1, Eq. (7).
  The paper uses $\hbar=1$. Its $P(s)$ is the projection for the fixed
  path. `assisted_scaled` gives its $i[\partial_s P,P]/\tau$ correction
  with $\hbar$ restored. The results here derive the estimates by an
  explicit two-level calculation.
* Quadrivium Press, *Quantum Mechanics*, [§4.5, lines 539–565](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L539-L565)
  and [§1.3, lines 359–367](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-01-stern-gerlach.md#L359-L367)
  explain the half-angle and the phase relative to a reference path.
  See [Spin](Spin.md) for conversion between rotation conventions.
* Z.-Y. Jin and J. Jing, [*Universal perspective on nonadiabatic quantum control*, §III.5](https://arxiv.org/html/2406.16016#S3.SS5.p2.5),
  describe auxiliary control for following an instantaneous eigenstate.
  Their three-level example supplies context for the terminology.
