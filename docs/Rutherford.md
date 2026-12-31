# Coulomb scattering at a fixed energy

How much flux reaches a detector that accepts a fixed range of scattering
angles? For the Coulomb potential $V(r)=-k/r$, take a wave number $\rho>0$.
Set $a=\hbar^2/(2m)$, $E=a\rho^2$, $\eta=-k/(2a\rho)$ and
$u=\sin^2(\theta/2)$.

For $0<\theta\le\pi$, [the Rutherford law](../QM/Rutherford/Differential.lean) is

$$
\frac{d\sigma}{d\Omega}=
\frac{\eta^2}{4\rho^2\sin^4(\theta/2)}
=\left(\frac{k}{4E}\right)^2\frac1{\sin^4(\theta/2)}.
$$

An [annular detector](../QM/Rutherford/Detector.lean) accepting all azimuths
and polar angles $0<\alpha\le\theta\le\beta\le\pi$ has cross section

$$
\sigma_{[\alpha,\beta]}
=\frac{\pi\eta^2}{\rho^2}
\left(\frac1{\sin^2(\alpha/2)}-\frac1{\sin^2(\beta/2)}\right).
$$

For example, at $\rho=1$ and $\eta=2$, the differential cross section
at $90^\circ$ is four times the value at $180^\circ$. Integrating the
backward hemisphere gives $4\pi$. The integration uses the solid-angle
weight $2\pi\sin\theta$. The cross section has units of area.
For any nonzero coupling it diverges as the detector's inner angle
$\alpha$ approaches zero. The scattering operator on square-integrable
wave packets remains unitary.

## Stationary calculation

The time-dependent calculation below determines the [partial-wave factors](../QM/Rutherford/Phase.lean)

$$
S_\ell=\frac{\Gamma(\ell+1+i\eta)}{\Gamma(\ell+1-i\eta)}.
$$

Lean proves unit modulus and the exact recurrence in $\ell$. The naive
angular sum encounters a singularity in the forward direction. The
proof treats each Legendre moment as a limit of convergent integrals.

Write $p_\ell(u)=P_\ell(1-2u)$ and initially take $\Re s>0$. The
[coefficient identity](../QM/Rutherford/Legendre.lean) and the two
endpoint values give a [recurrence](../QM/Rutherford/Moments.lean)
for the normalized integral

$$
M_\ell(s)=s\int_0^1 u^{s-1}p_\ell(u)\,du,\qquad
(\ell+1+s)M_{\ell+1}=(\ell+1-s)M_\ell .
$$

For $\Re s=0$, the [subtraction](../QM/Rutherford/Regularization.lean)

$$
J_s(p)=p(0)+s\int_0^1 u^{s-1}\big(p(u)-p(0)\big)\,du
$$

is integrable on each polynomial test. The [boundary limit](../QM/Rutherford/BoundaryValue.lean)
from $s=\varepsilon-i\eta$ as $\varepsilon\downarrow0$ gives
$S_0 J_{-i\eta}(p_\ell)=S_\ell$. This includes $\eta=0$.

The [angular functional](../QM/Rutherford/Amplitude.lean)
$(S_0 J_{-i\eta}(p)-p(0))/(2i\rho)$ therefore has moment
$(S_\ell-1)/(2i\rho)$ for the measure $du$. For tests vanishing at
zero, the forward term drops out and the nonforward kernel is

$$
f(u)=-\frac{\eta}{2\rho u} S_0 u^{-i\eta}.
$$

Its squared modulus gives the differential law above. These moment
identities do not assert pointwise convergence of the unregularized
Legendre series.

## Relation to time-dependent scattering

The [wave-operator proof](WaveOperators.md#asymptotic-completeness-for-every-coulomb-coupling)
establishes asymptotic completeness. On each fixed harmonic channel
[one unimodular multiplier](../QM/WaveOperators/FreeMultiplier.lean)
works for every radial packet. Hence the momentum distribution of a
packet confined to that channel is unchanged. Different channels can
interfere when superposed.

The stationary logarithm is $\log(2\rho r)$. Evaluating it on the free
ray gives $\log(4E|t|/\hbar)$. For the comparison using $\log|t|$, the
[time-dependent wave operators](../QM/WaveOperators/DollardPhaseShift.lean)
give the multiplier $c(E)S_\ell$, where $c(E)=\exp(-2i\eta\log(4E/\hbar))$.
It holds for every packet $x$ in the channel. Fourier identities are
almost everywhere for the specified packet.

Write $M_0=(c(E)S_0-1)/(2i\rho)$ and $K(u)=c(E)f(u)$. The theorem
[`scattering_rutherford`](../QM/Rutherford/Scattering.lean) proves

$$
\widehat{(S-I)x}(\xi)=2i\rho\left[M_0+\int_0^1
K(u)(p_\ell(u)-1)\,du\right]\widehat x(\xi)
$$

and the differential formula for $|K|^2$ at every strictly positive
deflection. The integral is absolutely convergent after subtraction.
[Changing the comparison scale](../QM/WaveOperators/StationaryPhase.lean)
to $\log(4E|t|/\hbar)$ gives $S_\ell$ itself. In that convention
[`stationary_boundary`](../QM/Rutherford/Stationary.lean) identifies the
Fourier action of $(S-I)/(2i\rho)$ as a limit of integrable angular moments.

These are identities for wave packets and angular tests. A plane wave
of exactly specified momentum lies outside the packet Hilbert space.
The cross section is the square of the nonforward angular kernel, with
the usual outgoing-wave normalization. A separate preparation and
detector limit would be needed to derive it as a ratio of measured fluxes.

## Why these moments fix the cross section

Suppose another complex constant and kernel give the same subtracted
moments for every angular order. The zeroth moment determines the
constant. If $uK(u)$ is integrable on $(0,1]$, then subtracting the
representations gives zero integrals against every positive power of $u$.
[The triangular coefficient argument](../QM/Rutherford/AngularUniqueness.lean)
uses the nonzero highest coefficient of each shifted Legendre polynomial.

[Polynomial approximation](../QM/Rutherford/MomentDensity.lean)
then shows that the weighted difference is zero almost everywhere.
Theorem [`kernel_unique`](../QM/Rutherford/KernelUniqueness.lean)
gives uniqueness up to a null set. For continuous representatives on
$(0,1]$, `unique_differential` recovers the stated law at every positive
angle through $\pi$. The assumption permits a $1/u$ singularity. It
does not address extra distributions supported at the forward point
beyond the single constant in this representation.

## Source

The [scattering notes, chapter 13](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L275-L322)
give the amplitude, differential law and forward divergence.
[Lines 383–426](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L383-L426)
discuss the phase shift and partial-wave expansion. The source calls
the wave number $k$. Here $k$ is the coupling and $\rho$ is the wave
number. The moment regularization and acceptance integral are derived
in Lean.
