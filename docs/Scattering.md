# Tunneling through a finite rectangular barrier

For every incident energy $0<E<V_0$, a finite rectangular barrier transmits
a strictly positive fraction of the incident flux. Widening the barrier
strictly reduces that fraction. At energies above the barrier, interference
can instead give perfect transmission.

Import [`QM.Scattering`](../QM/Scattering.lean). The combined statement
[`subbarrier_solution`](../QM/Scattering/UnitIncident.lean) constructs a
stationary wave with incident amplitude one, gives both exterior forms,
proves flux conservation and $0<T<1$, and supplies the formula below.
Unless qualified, declaration names in the barrier sections are relative
to `QM.Scattering.Problem`.

## Model and matching

The [problem data](../QM/Scattering/Profiles.lean) specify mass $m>0$,
reduced Planck constant $\hbar>0$, incident energy $E>0$ and a potential of
height $V_0$ on $[L,U]$, zero outside. Write

$$
a=U-L>0,\qquad k=\frac{\sqrt{2mE}}{\hbar},\qquad
q=\frac{2m(V_0-E)}{\hbar^2}.
$$

The derivation keeps $\hbar$ symbolic. `stationary` and
`unitWave_stationary` specialize it to Physlib's `Constants.ℏ` to use
Physlib's stationary-wave definition and current theorem.

Start at the right face with transmitted amplitude one. Let $d=U-x$.
The [three pieces](../QM/Scattering/Matching.lean) of the wave are

$$
\begin{aligned}
\psi_L(x)&=A e^{ik(x-L)}+B e^{-ik(x-L)},\\
\psi_M(x)&=C(d)-ik S(d),\\
\psi_R(x)&=e^{ik(x-U)}.
\end{aligned}
$$

The real functions satisfy $C'=qS$, $S'=C$, $C(0)=1$ and $S(0)=0$.
In particular $C^2-qS^2=1$ by `QM.Scattering.Modes.invariant`.

| Energy | Interior scale | $C(d)$ | $S(d)$ |
|---|---|---|---|
| $E<V_0$ | $\kappa=\sqrt{q}$ | $\cosh(\kappa d)$ | $\sinh(\kappa d)/\kappa$ |
| $E=V_0$ | $q=0$ | $1$ | $d$ |
| $E>V_0$ | $p=\sqrt{-q}$ | $\cos(pd)$ | $\sin(pd)/p$ |

At $U$ the common value and slope are $1$ and $ik$. At $L$ the matching
conditions are

$$
A+B=C(a)-ikS(a),\qquad ik(A-B)=-qS(a)+ikC(a).
$$

With $g=(q+k^2)/(2k)$ their unique solution is
$A=C(a)+i(g-k)S(a)$ and $B=-igS(a)$. The four equalities are
`match_upper`, `match_upper_slope`, `match_lower` and `match_lower_slope`.
`amplitudes_unique` fixes $A,B$ for this outgoing normalization.

[Joining the pieces](../QM/Scattering/Wave.lean) gives `wave_contDiff`
and `wave_equation`. The wave is globally $C^1$ and its second derivative
satisfies $\psi''=2m(V-E)\psi/\hbar^2$ off the two faces. No second
derivative at a potential jump is assumed.

## From amplitudes to flux

`current_conserved` uses the one-dimensional current
$j=(\hbar/m)\operatorname{Im}(\overline{\psi}\,\psi')$.
The equal exterior wave numbers make the velocity factors cancel, giving

$$
|A|^2=1+|B|^2,\qquad R=|B|^2/|A|^2,\qquad T=1/|A|^2.
$$

`incident_balance` derives the identity from the interior invariant, and
`incident_balance_from_current` recovers it from Physlib. `unitWave_left`
and `unitWave_right` give the alternative normalization with incoming
coefficient one in the common coordinate $x$. `unit_flux` proves
$|r|^2+|t|^2=1$ in that convention.

The stationary wave is a scattering solution on the whole line.
Its right-hand modulus is constant and nonzero on a set of infinite length.
`wave_not_square_integrable` and `unitWave_not_square_integrable` therefore
exclude both normalizations from $L^2(\mathbb R)$. The incoming amplitude
sets a flux scale. A normalizable wave packet would require a superposition
over energies. The argument uses no assumption of essential self-adjointness
for the rectangular-barrier Hamiltonian.

## Transmission laws and limits

The [transmission calculation](../QM/Scattering/Transmission.lean) gives
$T=[1+g^2 S(a)^2]^{-1}$. For $0<E<V_0$, `transmission_below` specializes to

$$
T=\left(1+\frac{V_0^2\sinh^2(\kappa a)}{4E(V_0-E)}\right)^{-1}.
$$

`transmission_pos`, `transmission_lt_one_below` and `tunneling_strictAnti`
give the bounds and width monotonicity. The [width limits](../QM/Scattering/Width.lean)
`thin_limit` and `thick_limit` give 1 and 0 respectively. More precisely,
`thick_asymptotic` and `thick_ratio` give, for fixed $\Delta a$,

$$
\lim_{a\to\infty}e^{2\kappa a}T(a)=\frac{16 E(V_0-E)}{V_0^2},
\qquad
\lim_{a\to\infty}\frac{T(a+\Delta a)}{T(a)}=e^{-2\kappa\Delta a}.
$$

For $E>V_0$, `transmission_above` replaces $\sinh(\kappa a)$ by
$\sin(pa)$ and $V_0-E$ by $E-V_0$. For $V_0\ne0$, `resonance_iff`
characterizes $T=1$ exactly by $pa=n\pi$. At $E=V_0>0$ the affine interior
gives $T=[1+mV_0 a^2/(2\hbar^2)]^{-1}$ by `transmission_threshold`.
The [two-sided energy limit](../QM/Scattering/Energy.lean) `threshold_limit`
recovers the same value using $\sin y/y\to1$ and $\sinh y/y\to1$.
`transmissionAt` extends the response by zero for nonpositive energies
only to define a function on all reals.

## A reflectionless well

The [Pöschl–Teller calculation](../QM/Scattering.lean) uses Physlib's
integer family with $N>0$. After removal of the free oscillation and
normalization on the left, `Well.envelope_left` and `Well.envelope_right`
give limits 1 and $t(k)$. `Well.phase_product` and `Well.phase_norm` give

$$
t(k)=\prod_{n=1}^N\frac{k+in\kappa}{k-in\kappa},\qquad |t(k)|=1.
$$

`Well.unit_transmission` combines this calculation with Physlib's
reflectionlessness theorem for the generalized scattering states.

## Sources

The textbook comparison uses Quadrivium Press, *Quantum Mechanics*,
[§7.4 on probability current](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L316-L340),
[§7.6 on tunneling and resonances](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L456-L547)
and [exercises 20–21](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-07-one-dimensional-wave-mechanics.md#L757-L764).

The Lean dependencies are Physlib's [stationary current](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/PhyslibAlpha/QuantumMechanics/RectangularBarrier/ProbabilityCurrent.lean)
and [Pöschl–Teller scattering](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/Physlib/QuantumMechanics/PoschlTeller/Scattering.lean).
The latter cites [Erman and Turgut, arXiv 2411.14941](https://arxiv.org/abs/2411.14941v1).
The well results here concern asymptotic amplitudes and reflectionlessness.
They leave spectral completeness open.
