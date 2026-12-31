# The Weyl relation on the line

A position translation and a momentum kick both preserve probability. Their
order matters when two paths interfere. A loop of these operations changes
the phase by $pa/\hbar$. If one path takes this loop and the other is a
reference, the two output probabilities of an ideal balanced interferometer
are

$$
P_+=\frac{1+\cos(pa/\hbar)}2,\qquad
P_-=\frac{1-\cos(pa/\hbar)}2.
$$

At $pa=\pi\hbar$ the second port clicks with certainty, independently of
the input wavefunction. The result applies to every normalized state in
$L^2(\mathbb R,dx;\mathbb C)$.

## Why the order matters

[`QM.Wave.Weyl`](../QM/Wave/Weyl.lean) uses active translations by distance
$a$ and kicks by momentum $p$. In this chapter $p$ is a momentum increment.
A change of velocity $v$ corresponds to $p=mv$.

$$
(T(a)\psi)(x)=\psi(x-a),\qquad
(B(p)\psi)(x)=e^{ipx/\hbar}\psi(x).
$$

The operators `QM.Wave.translation` and `QM.Wave.FreeParticle.boost` are
complex-linear isometric equivalences of Hilbert space. The pointwise formulas
hold almost everywhere. The translation proof uses Lebesgue invariance to
transport exceptional null sets. The boost proof uses the unit modulus of the
phase. The two group laws and `weyl` give

$$
T(a)T(b)=T(a+b),\qquad B(p)B(q)=B(p+q),\qquad
B(p)T(a)=e^{ipa/\hbar}T(a)B(p).
$$

These equalities hold on the whole space. The [differential commutator](Wave.md)
uses a common domain for the unbounded generators. Here neither a derivative
nor a finite moment is required. `translation_continuous` and
`FreeParticle.boost_continuous` give continuity in Hilbert norm for each
state. The joint continuity theorems allow the input vector to vary too.

## Infinitesimal generators

[`WeakCCR`](../QM/Wave/WeakCCR.lean) differentiates these operators in
the Hilbert norm. `FreeParticle.translation_derivative_zero` yields
$T'(0)\psi=-iP\psi/\hbar$ on $D(P)$, and `FreeParticle.boost_derivative_zero`
gives $B'(0)\psi=iX\psi/\hbar$ on $D(X)$. The proof controls each scalar
difference quotient by the magnitude of its derivative at zero, then
applies dominated convergence in $L^2$.

`position_translation` proves $XT(a)\psi=T(a)X\psi+aT(a)\psi$ for every
$\psi\in D(X)$. Taking the inner product with $\psi$ gives

$$
\langle X\psi,T(a)\psi\rangle-\langle T(-a)\psi,X\psi\rangle
= a\langle\psi,T(a)\psi\rangle.
$$

For $\psi$ also in $D(P)$, both derivatives on the left at $a=0$ use
only $P\psi$. This gives the [weak commutator and uncertainty bound](Wave.md)
on the entire intersection.

## A measurable phase difference

Write $L=B(p)T(a)B(-p)T(-a)$. The rightmost operation acts first.
`FreeParticle.weyl_loop` gives $L\psi=e^{ipa/\hbar}\psi$.
The loop alone leaves every Born probability invariant. In a two-path
experiment this phase is relative to a reference arm.

The model assumes ideal balanced splitting and recombination with the output
vectors $(\psi+L\psi)/2$ and $(\psi-L\psi)/2$. `brightOutput` and `darkOutput`
encode these choices. `loop_bright` and `loop_dark` compute their squared
norms. `loop_total` proves that their sum is $\|\psi\|^2$ for arbitrary
inputs, and `loop_switch` proves the unit-probability prediction above.
This model specifies the path amplitudes directly. It leaves the microscopic
dynamics of a beam splitter outside its scope.

## Displacement and free motion

Symmetric ordering fixes the phase of a combined displacement,

$$
W(a,p)=T(a/2)B(p)T(a/2),\qquad
(W(a,p)\psi)(x)=e^{ip(x-a/2)/\hbar}\psi(x-a).
$$

`displacement_mul` and `displacement_symm` give

$$
W(a,p)W(b,q)=e^{i(pb-qa)/(2\hbar)}W(a+b,p+q),\qquad
W(a,p)^{-1}=W(-a,-p).
$$

`displacement_jointly_continuous` proves continuity in both parameters
and the input vector together. The position detector is transported by
$a$. `born_displacement` gives the
pushforward measure. `displacement_position_projection` additionally
identifies the accepted part of the wavefunction before renormalization.

In frequency space, a kick shifts cyclic frequency by
$\delta=p/(2\pi\hbar)$. With $\mathsf p(k)=2\pi\hbar k$, the corresponding
operator `dualDisplacement` acts by

$$
(\widehat W(a,p)\phi)(k)
=e^{-ia(\mathsf p(k)-p/2)/\hbar}\phi(k-\delta).
$$

`momentumLaw_dualDisplacement` gives the shift of the full physical momentum
measure by $p$. `dualDisplacement_momentum_window` gives the transformation
of the filtered frequency amplitude. `frequencyFlow_dualDisplacement` uses
the free-particle energy $\mathsf p(k)^2/(2m)$ to obtain the exact
displacement after time $t$, namely $(a+tp/m,p)$.

## Fourier correspondence

[`QM.Wave.WeylFourier`](../QM/Wave/WeylFourier.lean) connects both
representations. The argument starts on integrable square-integrable
functions and extends by density of Schwartz functions. The Fourier
convention is the one in [wave mechanics](Wave.md).

| Result | Declaration in `QM.Wave.FreeParticle` |
|---|---|
| $\mathcal F W(a,p)=\widehat W(a,p)\mathcal F$ | `fourier_displacement` |
| A momentum detector shifted by $p$ accepts the displaced original output | `displacement_momentum_projection` |
| $U(t)W(a,p)=W(a+tp/m,p)U(t)$ | `propagator_displacement` |
| A detector shifted by $a+tp/m$ recovers the original position probability at time $t$ | `moving_position_event` |
| The displaced flat-band packet assigns probability $1/2$ to $[p,p+\pi\hbar K]$ for every $K>0$ | `displaced_packet_lower_half` |

These identities use the quadratic kinetic energy of a free nonrelativistic
particle with arbitrary positive mass and reduced Planck constant.

## Strong derivatives on the common domain

[WeylDerivative](../QM/Wave/WeylDerivative.lean) proves
`FreeParticle.displacement_derivative_zero`. For $\psi\in D(X)\cap D(P)$,

$$
\left.\frac{d}{dr}W(ra,rp)\psi\right|_{r=0}
=\frac{i}{\hbar}\big(pX\psi-aP\psi\big).
$$

This derivative is taken in Hilbert norm. The product rule
`unitary_action_derivative` requires joint continuity of the bounded
action and differentiability on the chosen vector.
[FreeDynamics](../QM/Wave/FreeDynamics.lean) applies the result to the
free displacement law above. [OscillatorDynamics](../QM/Wave/OscillatorDynamics.lean)
uses the phase-space rotation proved in
[FourierRevival](../QM/Wave/FourierRevival.lean). Both applications recover
domain membership and the graph identities for unbounded position and
momentum. The [wave guide](Wave.md#free-propagation-spreading-and-two-time-uncertainty)
gives the resulting two-time position bound and its Gaussian equality case.
