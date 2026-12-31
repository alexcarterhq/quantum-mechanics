# A coherent oscillator in the number basis

A number measurement on a coherent state has a Poisson distribution.
Two coherent states with different labels still have nonzero overlap.

Import [`QM.Coherent`](../QM/Coherent.lean) and open its namespace.
The Hilbert space `Space` is complex $\ell^2(\mathbb N)$.
The inner product is linear in its second argument.

## State, measurements and overlap

For $\alpha\in\mathbb C$ put $\mu=|\alpha|^2$. The coefficients of
`state α` and its number measurement law are

$$
c_n(\alpha)=e^{-\mu/2}\frac{\alpha^n}{\sqrt{n!}},
\qquad P_\alpha(n)=e^{-\mu}\frac{\mu^n}{n!}.
$$

[`State.lean`](../QM/Coherent/State.lean) proves square summability and
`norm_state` by the exponential series. `poisson_weight` and
`poisson_hasSum` give the Born weights and their total mass.
`number_mean` and `number_variance` prove that the mean and variance
of occupation both equal $\mu$. The proofs sum the full series. `state_zero_label` identifies the vacuum at $\alpha=0$.

`overlap` computes the complex inner product, including its phase.
`overlap_sq` and `nonorthogonal` give

$$
|\langle\alpha|\beta\rangle|^2
=\exp\bigl(-|\alpha-\beta|^2\bigr)>0.
$$

## The ladder operators and their domains

[`Ladder.lean`](../QM/Coherent/Ladder.lean) constructs $a$ and $a^\dagger$
as linear maps from the dense submodule

$$
D=\left\{v\in\ell^2:\sum_{n=0}^\infty n |v_n|^2<\infty\right\}
$$

into $\ell^2$. Its characterizations are `mem_domain_iff` and
`upper_mem_iff`. The actions are
$(av)_n=\sqrt{n+1}\,v_{n+1}$, $(a^\dagger v)_0=0$ and
$(a^\dagger v)_{n+1}=\sqrt{n+1}\,v_n$.
`adjoint_pairing` proves the inner product identity on $D$.
`annihilation_unbounded` excludes every finite operator norm bound.
`commutator` requires both products to be defined. `commutator_state`
discharges those requirements for all coherent states.

`annihilation_eigenstate` gives $a|\alpha\rangle=\alpha|\alpha\rangle$.
`normalized_eigenstate_iff` proves the converse up to a scalar of unit
modulus. It follows from the recurrence for the coefficients.

[`Number.lean`](../QM/Coherent/Number.lean) defines $N=a^\dagger a$ by
composition. For $v\in D$, `number_domain_iff` requires exactly
$\sum_n n^2 |v_n|^2<\infty$. `number_apply` gives $(Nv)_n=n v_n$.
`energy_domain_iff` identifies the energy and number domains inside $D$
when $\hbar\omega\ne 0$. `hamiltonian_factorization` proves
$H=\hbar\omega(N+\tfrac12)$ on this domain. `energy_expectation` relates
the operator expectation to the spectral mean.

## Uncertainty and classical motion

Write $X=q(a+a^\dagger)$ and $P=ip(a^\dagger-a)$. For any normalized
$v\in D$, [`Quadrature.lean`](../QM/Coherent/Quadrature.lean) proves
`uncertainty` for every pair of real trial centers $x,y$ with $2qp=\hbar$,

$$
\|(X-x)v\|\,\|(P-y)v\|\ge\hbar/2 .
$$

The proof uses the imaginary part of an inner product, so products of
the unbounded operators need no further domain assumptions. Taking the
centers to be the actual means gives `minimum_uncertainty` for every
coherent state at positive $\hbar$.

[`Motion.lean`](../QM/Coherent/Motion.lean) uses the physical scales
$q=\sqrt{\hbar/(2m\omega)}$ and $p=m\omega q$ for positive $\hbar,m,\omega$.
For $\alpha_t=e^{-i\omega t}\alpha$, `meanX_eq` and `meanP_eq` give
$\langle X\rangle_t=2q\operatorname{Re}\alpha_t$ and
$\langle P\rangle_t=2p\operatorname{Im}\alpha_t$. `ehrenfest` differentiates
these quantum expectations to obtain

$$
\frac{d\langle X\rangle_t}{dt}=\frac{\langle P\rangle_t}{m},
\qquad
\frac{d\langle P\rangle_t}{dt}=-m\omega^2\langle X\rangle_t .
$$

`meanX_deviation`, `meanP_deviation` and `minimum_uncertainty_orbit`
show that $\Delta X=q$, $\Delta P=p$ and $\Delta X\,\Delta P=\hbar/2$
for all real times.

## Dynamics and the closed energy operator

[`Flow.lean`](../QM/Coherent/Flow.lean) treats an arbitrary real sequence
of angular frequencies $f_n$. The map `unitary f t` multiplies each mode by
$e^{-i f_n t}$. `flow_continuous` gives strong continuity for every state.
`flow_differentiableAt_iff` proves that the strong derivative exists
precisely when $(f_n v_n)_n\in\ell^2$. The forward implication uses continuous
coordinate evaluations. The converse bounds the difference quotients and
passes to the Hilbert norm by dominated convergence of the squared errors.
`flow_unique` proves uniqueness even for coordinatewise solutions.

[`Oscillator.lean`](../QM/Coherent/Oscillator.lean) takes
$E_n=\hbar\omega(n+\tfrac12)$. The coherent state belongs to the energy
domain. The mean and variance in `energy_mean` and `energy_variance` are
$\hbar\omega(\mu+\tfrac12)$ and $(\hbar\omega)^2\mu$.
`schrodinger` establishes $i\hbar\,\dot\psi=H\psi$ in $\ell^2$.
`orbit_eq` retains the ground-state phase and `survival` gives

$$
\psi(t)=e^{-i\omega t/2}|\alpha_t\rangle,\qquad
|\langle\alpha|\psi(t)\rangle|^2
=\exp\bigl(-4\mu\sin^2(\omega t/2)\bigr).
$$

`one_period` proves $\psi(t)=-|\alpha\rangle$ when $\omega t=2\pi$.
`state_series` reconstructs the coherent superposition in any complete
orthonormal number basis.

[`EnergyBasis.lean`](../QM/Coherent/EnergyBasis.lean) transports the solution
to [`QM.Wave.EnergyBasis`](../QM/Wave/EnergyBasis.lean) when the given
levels agree with $E_n$. The operator there is the self-adjoint closure
of the operator on finite mode sums. `mem_closed_domain` and
`closed_schrodinger` establish the equation on this domain.
`closed_solution_unique` proves uniqueness for any differentiable solution
in the domain with the prescribed initial value and $\hbar\ne0$.

## Position-space wavefunction

[`Hermite.lean`](../QM/Coherent/Hermite.lean) derives the generating series
of the physicists' Hermite polynomials from the complex Taylor series
of $e^{-z^2}$. In [`Gaussian.lean`](../QM/Coherent/Gaussian.lean),
`gaussian_series` sums the oscillator wavefunctions at every $x$. Write
$\xi=\sqrt{\hbar/(m\omega)}$ and let $\phi_0$ be the normalized ground state.
For $z=\alpha/\sqrt 2$, the resulting wavefunction at time zero is

$$
\psi_\alpha(x,0)=\phi_0(x)
  \exp\bigl(-|\alpha|^2/2+2(x/\xi)z-z^2\bigr).
$$

The pointwise calculation alone does not identify the Hilbert-space limit.
[`Position.lean`](../QM/Coherent/Position.lean) uses convergence in measure
and an almost-everywhere convergent subsequence of finite sums.
`inBasis_gaussian_ae` identifies the two limits almost everywhere.
`gaussian_normalized` proves $\int_{\mathbb R}|\psi_\alpha(x,0)|^2\,dx=1$.

[`Wave.lean`](../QM/Coherent/Wave.lean) applies the construction to
[`QM.Wave.Oscillator`](../QM/Wave/Oscillator.lean) on $L^2(\mathbb R)$.
Theorems `wave_differentiable`, `wave_mem_domain`, `wave_equation` and
`wave_unique` refer to this oscillator's self-adjoint Hamiltonian.
`wave_ae` gives the evolved wavefunction including its global phase.
`wave_density`, `position_probability` and `density_integral` identify
the probability of every measurable event $S$ as

$$
\Pr(X\in S;t)=\int_S \rho_t(x)\,dx,\qquad
\rho_t(x)=\frac{1}{\sqrt\pi\,\xi}
  \exp\!\left[-\left(\frac{x-\langle X\rangle_t}{\xi}\right)^2\right].
$$

[`Moments.lean`](../QM/Coherent/Moments.lean) independently integrates the
first and second centered moments using the orthogonality and normalization
of the first two Hermite polynomials. `position_integral` and
`position_variance_integral` give $\langle X\rangle_t$ and $q^2$ from the
wavefunction. For a real label $a$, `real_displacement_density` recovers
the textbook expression with $\beta=q=\xi/\sqrt2$ and $x_0=2qa$,

$$
\rho_t(x)=(\beta\sqrt{2\pi})^{-1}
  \exp\!\left[-\frac{(x-x_0\cos\omega t)^2}{2\beta^2}\right].
$$

## Weyl displacements

The [Weyl module](../QM/Wave/Weyl.lean) uses the convention
$D(d,k)\psi(x)=e^{ik(x-d/2)/\hbar}\psi(x-d)$. In
[`Displacement.lean`](../QM/Coherent/Displacement.lean), `displaced_ground`
proves the identity of Hilbert vectors

$$
|\alpha\rangle = D(2q\operatorname{Re}\alpha,2p\operatorname{Im}\alpha)|0\rangle .
$$

The half-shift in the Weyl phase is needed for this exact equality.
`displaced_orbit` gives the same identity along the orbit with the
zero-point phase attached.

[`Covariance.lean`](../QM/Coherent/Covariance.lean) proves the two graph
identities $XD(d,k)=D(d,k)X+dD(d,k)$ and $PD(d,k)=D(d,k)P+kD(d,k)$ on
the respective maximal domains of the self-adjoint position operator
and the Fourier momentum operator. In
[`Observable.lean`](../QM/Coherent/Observable.lean), `wave_mem_position`
and `wave_mem_momentum` verify both domain conditions.
`wave_position_moments` and `wave_momentum_moments` recover the means and
standard deviations for these operators in $L^2(\mathbb R)$.
`wave_attains_minimum` compares the product of these standard deviations
with that of every unit vector on their common domain by using
[`FreeParticle.heisenberg_full`](../QM/Wave/WeakCCR.lean).

## Source passages

The catalog distinguishes the papers' statements from the extensions
proved here. Each link below identifies the part used for this model.

* [arXiv 2404.11272, Eq. 34](https://arxiv.org/html/2404.11272#S5.E34)
  and [Eq. 35](https://arxiv.org/html/2404.11272#S5.E35) give the bare
  oscillator's number expansion and eigenvector equation.
  [Archived HTML](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2404.11272.html).
  The model starts from the series and establishes the Weyl displacement
  identity in position space. Exponentiating a linear combination of
  unbounded ladder operators and treating the coupled Jaynes–Cummings
  system remain outside this development.
* [arXiv 2409.08032, §II.B](https://arxiv.org/html/2409.08032#S2.SS2.p1.1)
  discusses the uncertainty minimum and classical oscillator motion.
  [Eq. 4](https://arxiv.org/html/2409.08032#S2.E4) gives the complex-label
  Fock expansion. [Archived HTML](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2409.08032.html).
* [arXiv 1809.07287](https://arxiv.org/abs/1809.07287),
  [TeX lines 692–706](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1809.07287/QuantumBezier_arXiv.tex#L692-L706)
  gives the Poisson law and mean for a real displacement. The Lean proofs
  allow any complex label and also compute the variance.
* Madsen, *A Quantum Mechanic's Guide*, [coherent-state exercise,
  lines 3830–3873](https://github.com/madsenmj/book-quantum-mechanics/blob/364bd956f89122fb535582f8e4529c63ed069cec/src/part3.tex#L3830-L3873),
  gives the annihilation equation, uncertainty minimum and moving
  Gaussian for a displaced state with zero initial mean momentum.
