# Time-dependent scattering

Wave operators relate free motion at large positive or negative times
to motion in a potential. The two limits describe outgoing and incoming
states.

Import [`QM.WaveOperators`](../QM/WaveOperators.lean) and open its namespace.
Let \(K\) be the free Hamiltonian for mass \(m>0\) and action scale
\(\hbar>0\). For any real \(V\in L^2(\mathbb R^3)\), `Particle.exists_wave`
proves that both strong limits exist.

\[
  \Omega_\pm=\operatorname{s-lim}_{s\to\pm\infty}
     e^{isH/\hbar} e^{-isK/\hbar},\qquad H=K+V .
\]

Both operators act on all of \(L^2(\mathbb R^3)\). The theorem
`Potential.compact` covers essentially bounded, almost everywhere measurable
potentials with compact support. Square integrability also allows local
singularities.

The unscreened Coulomb potential needs a different comparison because
\(1/|x|\) fails to be square-integrable at infinity. The [Dollard
construction](#coulomb-scattering-with-the-dollard-phase) gives
[asymptotic completeness](#asymptotic-completeness-for-every-coulomb-coupling)
for either sign of the coupling.

## What the limit predicts

A `Particle` stores `h : QM.Hbar` and a strictly positive mass. A `Potential` stores the real function `val` and a proof `square : MemLp val 2 volume`. With these parameters `P` and `V`, write `Ω := P.wave V d`, where `d` is `.incoming` or `.outgoing`. The filter parameter \(t\) tends to \(+\infty\). Physical time \(s=\) `d.time t` is \(-t\) for incoming and \(t\) for outgoing.

* `Ω.W` is a linear isometry. `P.wave_asymptotic V d x` proves \(\|U(s)\Omega x-U_0(s)x\|_2\to0\) for every free state \(x\).
* `Ω.mem_range_iff_asymptote` gives the converse. The range consists precisely of states that have a free asymptote in that direction. `Ω.range_eq_reverse` identifies it with the domain of convergence of the reversed comparison.
* `Ω.range_closed`, `Ω.in_range` and `Ω.in_orthogonal` show that the scattering subspace is closed and reduces the interacting evolution. On this range `Ω.back` recovers the free state. `Ω.back_defect` gives the exact squared residual off the range.
* `Ω.intertwines` gives \(U(r)\Omega=\Omega U_0(r)\) for every finite \(r\). `Ω.diagonalMeasure`, `Ω.energyLaw` and `Ω.event` transport the full energy statistics and all Borel projections. `Ω.domain_iff` and `Ω.generator` give \(\Omega x\in D(H)\) exactly when \(x\in D(K)\), with \(H\Omega x=\Omega Kx\) there.

The scattering operator is `P.S V`, defined as \(S=\Omega_+^*\Omega_-\). It is a contraction that commutes with free time evolution and every free energy event. For any incoming free state \(x\),

\[
  \|x\|^2-\|Sx\|^2
   = \|\Omega_-x-\Omega_+Sx\|^2 .
\]

`WaveOperator.transfer_defect` proves this identity. `scattering_asymptote_iff` characterizes exactly when \(Sx\) is the outgoing asymptote. `P.S_unitary_iff V` proves that \(S\) is unitary if and only if the two ranges coincide. For the full L² potential class the formalization leaves equality of the ranges and asymptotic completeness open. The next section proves both for a smaller class. A bound-state sector would preclude surjectivity of a wave operator onto the entire interacting space.

## Completeness for a small bounded integrable potential

Assume \(V\) is real, integrable and \(|V|\le C\) almost everywhere. This implies \(V\in L^2\). Write \(D=(m/(2\pi\hbar))^{3/2}\). `Particle.Small` requires a split time \(a>0\) with
\[
  a C + 2D\,\|V\|_1/\sqrt a < \hbar .
\]
The condition is sufficient. The proof imposes no smoothness, compact support, sign or symmetry assumption.

`Particle.small_surjective` and `Particle.small_range` prove that both wave operators cover the entire interacting Hilbert space. `Particle.smallUnitary` packages the resulting unitary identification. `Particle.small_absolutelyContinuous` proves that every spectral law of \(H\) is absolutely continuous, and `Particle.small_energy_nonnegative` gives zero weight to negative energies. `Particle.small_S_unitary`, `Particle.small_S_probability` and `Particle.small_S_flight_uniform` give unitary scattering and normalized outgoing velocity predictions for every normalized incoming state.

The argument factors \(V=NM\) with \(M=\sqrt{|V|}\), \(N=\operatorname{sgn}(V)\sqrt{|V|}\). `Particle.dispersive` bounds \(\|U_0(s)u\|_\infty\) by \(D|s|^{-3/2}\|u\|_1\) in three dimensions. `Localizer.localized_short` and `Localizer.localized_long` bound \(\|M U_0(\pm t)N\|\) by \(C\) up to time \(a\) and \(D\|V\|_1 t^{-3/2}\) afterwards. The combined kernel \(k\) has exactly the integral displayed on the left above.

For \(g(t)=\|M U(\pm t)x\|\), `Factored.duhamel` and `Factored.duhamel_bound` give
\[
 \hbar\, g(t) \le \hbar\,\|M U_0(\pm t)x\| +
          \int_0^t g(s) k(t-s)\,ds .
\]
The free term is integrable on Gaussian translates. `volterra_integrable` applies the inequality to finite-time truncations and bounds their integrals independently of the cutoff. `Factored.reverse_cook` then constructs the reversed wave operator. The proof of `Localizer.complete` also applies to other bounded square-integrable factorizations.

### Spectrum and an explicit square well

`Particle.small_equivalence` proves \(H=\Omega_\pm K\Omega_\pm^{-1}\), with equality of operator domains. `Particle.small_spectrum` and `Particle.small_continuousSpectrum` identify both spectra with \([0,\infty)\). `Particle.small_pointSpectrum` rules out all eigenvalues, including zero.

For a finite-volume Borel set \(E\), `Particle.step_small` applies to \(V=c\,\mathbf 1_E\) of either sign under the bound \(|c|(a+2D|E|/\sqrt a)<\hbar\). In particular `Particle.ballWell p r a` is the potential
\[
  V(q)=-\frac{\hbar}{2(a+2D|B(p,r)|/\sqrt a)}\,\mathbf 1_{\{\|q-p\|<r\}}.
\]
For any \(r,a>0\), `Particle.ballWell_nonzero` proves that this attractive potential is nonzero in \(L^2\). `Particle.ballWell_complete` and `Particle.ballWell_continuousSpectrum` verify the claimed scattering and spectral conclusions on this concrete example.

## Where the assumptions enter

1. `WaveOperator.exists_of_dense_span` uses the norm isometry of each finite comparison to extend convergence on any total family. No domain restriction survives this step.
2. `compareAt_derivative` and `path_speed` give Cook's derivative on a reference orbit inside both operator domains. Its norm is \(\|(H-K)U_0(s)x\|/\hbar\). `cook` requires an integrable scalar upper bound on a tail for each member of a total family. The tail may vary with the state. `CookBound.error_le` integrates the bound from any later time.
3. `IsPerturbation.selfAdjoint` uses the essential self-adjointness form of Kato–Rellich and a reverse graph estimate to identify the self-adjoint operator with the sum on \(D(K)\). `Particle.total_domain` and `Particle.total_selfAdjoint` specialize this argument. In three dimensions, the factor \((1+\|\xi\|^2)^{-1}\) lies in \(L^2\). Cauchy–Schwarz and inverse Plancherel give `Particle.kinetic_bound`. Approximating \(V\) by bounded Schwartz functions then proves `Potential.relative_bound` with every positive relative coefficient.
4. The cyclic frequency \(\xi\) has momentum \(2\pi\hbar\xi\). `P.scale` is \(c=(2\pi\hbar)^2/(2m)\). `P.free n` is the maximal Fourier multiplier by \(c\|\xi\|^2\) in dimension \(n\). `P.free_frequency` derives its exact phase from the spectral propagator, including on states outside its domain.
5. `Gaussian.packet hρ p` has frequency profile \(e^{-\rho\|\xi\|^2-2\pi i\langle p,\xi\rangle}\), with \(hρ\) a proof of \(\rho>0\). For any fixed width these translates are total by `Gaussian.packet_span`. `Gaussian.packet_unit` gives normalization at \(\rho=\pi/2\). In dimension \(n\), `P.packet_evolution` gives the full a.e. amplitude
   \[
     (\pi/z)^{n/2}e^{-\pi^2\|x-p\|^2/z},
     \qquad z=\rho+i(c/\hbar)s.
   \]
   The power uses Lean's complex power. `P.dispersion` bounds the amplitude by \((\pi\hbar/c)^{n/2}|s|^{-n/2}\) away from zero time.

In dimension three, set \(C=(\pi\hbar/c)^{3/2}\). Along each test packet the perturbation norm is bounded by \(C\|V\|_2t^{-3/2}\). Integrating from \(b>0\), `P.wave_error` and `P.packet_asymptote_error` bound the finite-time error by

\[
  \frac{2C\|V\|_2}{\hbar\sqrt b}.
\]

The rate applies to the specified packets. The theorem for arbitrary states asserts strong convergence without a uniform rate in operator norm.

## Differential operator and distributional domain

`Particle.freeCore_essential` and `Particle.totalCore_essential` identify the Schwartz space as a common core. The actions on those tests are the kinetic differential expression \( -\hbar^2\Delta/(2m) \) and its sum with \(V\). `Particle.total_closure` and `Particle.total_adjoint` prove that the closure and the adjoint of this test operator both equal the self-adjoint operator used in scattering.

For arbitrary \(u,y\in L^2(\mathbb R^3)\), `Particle.distributional_graph` proves

\[
  y=-\frac{\hbar^2}{2m}\Delta u+Vu \text{ in } \mathcal S'
  \quad\Longleftrightarrow\quad u\in D(H),\quad Hu=y.
\]

The left side is defined before imposing any domain conditions. In particular `Potential.product_integrable` places \(Vu\) in \(L^1\) by Cauchy–Schwarz. Testing against conjugated Schwartz functions and using the adjoint characterization then gives the converse. `Particle.distributional_regular` recovers both the full kinetic domain and square-integrability of \(Vu\).

## Distributional time evolution

`Particle.laplacian_domain` identifies the domain with all \(u\in L^2\) for which \(\Delta u\) is an \(L^2\) distribution. This characterization applies to both \(K\) and \(H\). Time evolution also makes sense outside this common domain.

`Particle.DistributionSolution` requires norm continuity and the scalar equation \(i\hbar\,\partial_t\psi=H\psi\) against every Schwartz test at every time. `Particle.distribution_existsUnique` and `Particle.distribution_eq` give existence, uniqueness and agreement with the unitary orbit for every \(L^2\) initial state. The proof works first on an abstract essentially self-adjoint core. The time integral \(w(t)=\int_0^t\psi(s)\,ds\) belongs to \(D(H)\) and satisfies \(Hw(t)=i\hbar(\psi(t)-\psi(0))\) by `Particle.distribution_integrated`. Apply uniqueness for strong solutions to the integral of the difference of two weak solutions. This proves uniqueness for the weak equation.

`Particle.asymptotic_existsUnique` allows one incoming or one outgoing free asymptote \(x\) to replace the initial condition. `Particle.asymptotic_solution_iff` identifies the resulting trajectory with \(U(s)\Omega_\pm x\).

## Energy and position predictions

* `Particle.wave_energy` identifies the spectral measure of \(\Omega_\pm x\) with the pushforward of \(|\widehat x(\xi)|^2\,d\xi\) by \(c\|\xi\|^2\). The vector need not be normalized. The measure is a probability law for a unit vector.
* `Particle.free_absolutelyContinuous` uses polar integration and the inverse of \(r\mapsto cr^2\) at strictly positive radii. `Particle.range_absolutelyContinuous` and `Particle.range_energy_nonnegative` give absolute continuity and nonnegative energy in either scattering range. `Particle.singular_orthogonal` puts states supported on any Lebesgue-null energy set in the orthogonal complement of the range. `Particle.eigen_orthogonal` covers energy eigenvectors at every energy.
* `detector_projection` and `detector_weight` identify position restriction with an orthogonal projection whose weight is the Born mass. `Particle.escape_in_range` proves that the probability in a moving detector \(D_t\) tends to zero along the corresponding physical time direction whenever \(|D_t|/t^3\to0\). Each \(D_t\) is measurable and of finite volume. No measurability in \(t\) is required. `Particle.local_decay` covers any fixed finite-volume set. These are ordinary limits without time averaging.
* `Particle.free_escape` works in arbitrary dimension with volume condition \(|D_t|/t^n\to0\). The proof first bounds the Gaussian probabilities and then uses that each finite-time detector composed with the propagator is a contraction.

## Measuring velocity by time of flight

The Fourier convention is \(\widehat u(\xi)=\int e^{-2\pi i\langle q,\xi\rangle}u(q)\,dq\) on \(L^1\cap L^2\), extended by Plancherel. At physical time \(s\ne0\) write \(a=m/(2\pi\hbar s)\) and \(M_a(q)=e^{i\pi a\|q\|^2}\). `Particle.fresnel` and `Particle.fresnel_ae` give the free amplitude for every \(u\in L^2(\mathbb R^n)\),

\[
  (U_0(s)u)(q)= C_n(s) M_a(q)\,\widehat{M_a u}(a q)
  \quad\text{a.e.}
\]

`Particle.prefactor` uses the ratio
\[
  C_n(s)=
  \frac{(1/(1+i/a))^{n/2}}{(1/(1-ia))^{n/2}},
  \qquad |C_n(s)|^2=|a|^n.
\]
Each power is taken separately on the principal branch. `Particle.prefactor_norm_sq` follows from unitarity and the change of volume. The proof of the factorization first completes the square on a total set of translated Gaussians. Equality of bounded linear maps extends it to all \(L^2\) data.

`Particle.velocityLaw` assigns to a Borel set \(E\) the mass
\[
  \nu_x(E)=\int_{\{\xi:(2\pi\hbar/m)\xi\in E\}}|\widehat x(\xi)|^2\,d\xi.
\]
Its total mass is \(\|x\|^2\), so it is a probability law for \(\|x\|=1\). The detector `flightEvent s E` records \(q/s\in E\). Incoming observations use **negative** \(s=-t\), outgoing observations use \(s=t\), and both use \(t\to+\infty\).

* `Particle.free_flight_exact` gives the finite-time identity \(\Pr_{U_0(s)x}(q/s\in E)=\nu_{M_a x}(E)\) for normalized \(x\).
* `Particle.flight_error` bounds the absolute mass difference between an observed state \(u\) on that detector and \(\nu_x(E)\) by
  \[
    (\|u\|+\|x\|)\big(\|u-U_0(s)x\|+\|M_a x-x\|\big).
  \]
  In particular `Particle.wave_flight_uniform` proves convergence **uniformly over every measurable event** for \(u=U(s)\Omega_\pm x\) in the matching time direction. Events may depend on time without a boundary or regularity assumption. `Particle.flight_in_range` recovers \(x\) from the state using the adjoint wave operator.
* For the incoming state \(\Omega_- x\), `Particle.S_flight_iff` proves that the outgoing measurements converge to \(\nu_{Sx}\) on every Borel event **if and only if** \(\Omega_-x\in\operatorname{ran}\Omega_+\). For a unit vector `Particle.S_probability_iff` characterizes the same condition by normalization of \(\nu_{Sx}\). No equality of scattering ranges is assumed.

For the normalized initial packet `Gaussian.packet (half_pos Real.pi_pos) p`, `Particle.packet_flight_error` gives an explicit uniform bound at each positive comparison time \(t=|s|\). The contribution from the initial quadratic phase is \(O(t^{-1})\), and the difference between the interacting and free amplitudes contributes \(O(t^{-1/2})\).

## The state after velocity selection

`Particle.heisenbergFlight` is \(U(-s)\mathbf 1_{\{q/s\in E\}}U(s)\). `Particle.heisenbergFlight_projection` proves it is an orthogonal projection for each finite time. For a fixed Borel event \(E\), `Particle.wave_velocity_strong` proves convergence of **vectors**,
\[
 U(-s)\mathbf 1_{\{q/s\in E\}}U(s)\Omega_\pm x
   \longrightarrow
 \Omega_\pm \mathcal F^{-1}\mathbf 1_{\{(2\pi\hbar/m)\xi\in E\}}\mathcal F x.
\]
No probability is divided out here. For a positive limiting probability, `Particle.wave_velocity_possible` gives eventual positivity and `Particle.wave_velocity_select` proves convergence of the normalized branches. `Particle.free_velocity_strong` gives the free analogue in arbitrary dimension.

`Particle.wave_energy_from_velocity` identifies the full interacting energy measure on the wave state with the pushforward of \(\nu_x\) by \(v\mapsto m\|v\|^2/2\). `Particle.flight_energy_strong` identifies the limiting projection for \(\{q:m\|q/s\|^2/2\in B\}\) with the spectral projection \(\mathbf 1_B(H)\) on the wave range. This includes zero-probability outcomes.

## A controlled first Born approximation

Let `L : Localizer` represent a real \(V\in L^\infty\cap L^2\). `L.couple c` is \(cV\) with \(c\in\mathbb R\). An admissible probe \(x\) belongs to the free domain and has finite costs
\[
 C_\pm(x)=\hbar^{-1}\int_0^\infty \|V U_0(\pm t)x\|\,dt .
\]
`Localizer.packet_probe` verifies both conditions for the translated Gaussian packets. `Localizer.wave_integral` gives an exact integral for the wave-operator correction. `Localizer.orbit_difference` bounds the half-line trajectory difference by \(|c|C_\pm(x)\).

For outgoing test \(x\) and incoming state \(y\), `Localizer.firstBorn_formula` and `Localizer.firstBorn_derivative` identify the derivative at zero of the scattering amplitude,
\[
 B(x,y)=-\frac{i}{\hbar}\int_{-\infty}^{\infty}
   \langle U_0(t)x,V U_0(t)y\rangle\,dt .
\]
Lean expresses the time integral as the sum over both half-lines. `Localizer.firstBorn_error` proves the global bound
\[
 \left|\langle x,S(cV)y\rangle-\langle x,y\rangle-c B(x,y)\right|
 \le c^2\big[C_+(y)C_+(x)+C_-(x)C_-(y)+C_+(x)C_-(y)\big].
\]
The estimate holds for every real \(c\), even without the smallness condition for completeness.

### An observable change in the outgoing state

Consider the step potential `Particle.ballStep p r c` of signed height \(c\) on a ball of radius \(r>0\). Use the two unit packets `Gaussian.probe p` and `Gaussian.probe y` separated by at least \(2r\). `Particle.packet_ball_strict` proves that the centered packet has strictly greater free probability inside the ball at **every** time. The diagonal Born coefficient is \(-i/\hbar\) times this integrated probability, by `Localizer.firstBorn_region`. Thus `Localizer.firstBorn_ball_ne` gives distinct coefficients.

`Particle.ballThreshold_pos` proves a strictly positive threshold \(\delta\) determined by the Born difference, the free error constants and the completeness threshold. For every \(0<|c|<\delta\), `Particle.ball_scattering` proves that \(S\) is unitary and cannot be any scalar multiple of the identity. At least one of the two specified inputs \(x\) has \(|\langle x,Sx\rangle|^2<1\). This last deduction uses their nonzero overlap \(\exp(-\pi\|p-y\|^2)\), proved by `Gaussian.probe_overlap`. `Particle.exists_nontrivial_interval` gives the conclusion for every center and radius.

### Angular scattering seen at early and late times

For the same small nonzero step, `Particle.ball_angular_transfer` proves existence of a normalized incoming state \(x\) and an angular sector \(E\) with
\[
  \nu_x(E)=0,\qquad \nu_{Sx}(E)>0 .
\]
The sector is one side of a single threshold on the direction cosine with axis \(y-p\), where \(p,y\) are the Gaussian centers. The argument establishes existence of the input and threshold. It does not identify this input with either of the two probes.

`Particle.ball_sector_experiment` turns this into a position measurement on a single interacting state \(u=\Omega_-x\). As \(t\to+\infty\) the position probability in \(-E\) at time \(-t\) tends to zero, while the position probability in \(E\) at time \(t\) tends to a strictly positive value. Reflection of the early detector accounts for the sign in \(q/s\).

The proof uses energy conservation. If the angular law were unchanged for every input, energy selection would give invariance of the joint energy and direction law by `Particle.jointLaw_of_angularLaw`. These two variables recover the component of cyclic frequency along the chosen axis. `Particle.shift_expectation` expresses a translation expectation as a Fourier character integral of this joint law. Polarization would force \(S\) to commute with the translation, contrary to the distinct amplitudes of the two translated packets. `projection_transfer` turns a change of marginal probability into positive transfer across a threshold.

## Convergent Born series and the second-order amplitude

For real bounded integrable \(V\), apply the square-root factorization above. Define
\[
 K=\frac{a C+2D\|V\|_1/\sqrt a}{\hbar},\qquad a>0.
\]
`Localizer.root_ratio` identifies this number with the kernel integral divided by \(\hbar\). For \(|c|K<1\), `Localizer.couple_small` certifies completeness for \(cV\). Under the same test, `Localizer.packet_wave_hasSum` and `Localizer.packet_matrix_hasSum` give convergent power series for the wave operators acting on translated Gaussians and the corresponding scattering amplitudes. The two packets may have different centers and widths. The unscaled Gaussian vector need not have norm one.

More generally let \(V=NM\) with bounded square-integrable multipliers and take \(K=\hbar^{-1}\int_0^\infty k(t)\,dt\) for their localized free kernel. Suppose \(x,y\) are probes for \(M\). Set
\[
 A=\frac{\|N\|_{\rm bound}}{\hbar}\int_0^\infty\|M U_0(t)x\|\,dt,\quad
 B=\frac{\|N\|_{\rm bound}}{\hbar}\int_0^\infty\|M U_0(-t)y\|\,dt ,
\]
where \(\|N\|_{\rm bound}\) is the chosen essential upper bound. Write \(u_{\pm,j}\) for the wave coefficients `Localizer.bornVector`, with \(u_{\pm,0}(x)=x\). `Localizer.iterate_step` expands the final propagator by Duhamel's formula. At each stage the exact remainder retains an interacting propagator whose norm is one. For example, `Localizer.wave_remainder_bound` bounds the outgoing error through degree \(n\) by \(|c|(|c|K)^n A\). The incoming error uses \(B\). The matrix coefficients are
\[
 B_j(x,y)=\sum_{i=0}^j\langle u_{+,i}(x),u_{-,j-i}(y)\rangle.
\]
`Localizer.matrix_hasSum` identifies \(\sum_{j\ge0}c^j B_j(x,y)\) with \(\langle x,S(cV)y\rangle\) when \(|c|K<1\). `summable_norm_wave` and `summable_norm_matrix` prove absolute summability. For every real \(c\) and integer \(n\ge0\), `Localizer.matrix_remainder_bound` gives
\[
 \left|\langle x,S(cV)y\rangle-\sum_{j=0}^{n+1}c^j B_j(x,y)\right|
 \le |c|^{n+2}
 \left[K^{n+1}(A\|y\|+\|x\|B)+(n+1)K^n AB\right].
\]

`matrixCoefficient_zero` and `matrixCoefficient_one` recover the free overlap and first Born term. Put \(V_I(t)=U_0(-t)VU_0(t)\). `Localizer.secondBorn_formula` expresses the second coefficient as
\[
 B_2(x,y)=-\frac{1}{\hbar^2}\int_{t>s}
            \langle V_I(t)x,V_I(s)y\rangle\,ds\,dt .
\]
Lean uses three iterated integrals, over \(t>s>0\), \(t>0>s\) and \(0>t>s\), with the negative times parametrized by their magnitudes. `Localizer.secondBorn_error` is the explicit cubic estimate above at \(n=1\). These are Hilbert-space packet amplitudes. The formulas do not define scattering matrix elements between plane waves or differential cross sections.

### Coupling derivatives and conservation

Under the factorization and probe assumptions just used, `Localizer.wave_analytic` and `Localizer.matrix_analytic` prove real analyticity at every \(c\) with \(|c|K<1\). `wave_derivatives` and `matrix_derivatives` identify the \(n\)th derivatives at zero with \(n!\) times the corresponding coefficients. In particular `second_derivative` gives \(2 B_2\). The identity `wave_conservation` holds in either direction for every \(n>0\),
\[
 \sum_{i=0}^n\langle u_{\pm,i}(x),u_{\pm,n-i}(y)\rangle=0.
\]
This follows from isometry of each exact wave operator.

### Second-order limit for bounded square-integrable potentials

Here \(V\in L^\infty\cap L^2\) can have infinite \(L^1\) norm. Require probes for \(V\) itself. `wave_limit` and `S_limit` give strong convergence to the identity as \(c\to0\) on **all** states. On probes, `wave_derivative` and `S_derivative` are norm derivatives at zero. For the latter, `firstScattered_eq` gives
\[
 A y=\left.\frac{d}{dc} S(cV)y\right|_{c=0}
    =-\frac{i}{\hbar}\int_{\mathbb R}V_I(t)y\,dt .
\]
`firstBorn_probe_inner` gives \(B_1(x,y)=\langle x,Ay\rangle\). `weak_second_limit` proves
\[
 \lim_{c\to0,\ c\ne0}\frac{\langle x,S(cV)y\rangle-\langle x,y\rangle-c B_1(x,y)}{c^2}
 = B_2(x,y).
\]
`weakSecondBorn_formula` describes \(B_2\) by the same three ordered scalar integrals above. `weakSecondBorn_eq` identifies it with `secondBorn` wherever the stronger hypotheses apply. The proof estimates the change in each finite-time trajectory by the free contact cost and takes limits inside scalar integrals. This establishes an \(o(c^2)\) remainder at zero. The explicit \(O(|c|^3)\) estimate and convergent all-orders expansion use the earlier factorization hypotheses.

Finally, `weak_optical_identity` and `weak_optical_forward` give
\[
 B_2(x,y)+\overline{B_2(y,x)}=-\langle Ax,Ay\rangle,\qquad
 -2\operatorname{Re} B_2(x,x)=\|Ax\|^2 .
\]
The real part here corresponds to the convention \(S=I+c A+\cdots\). The proof uses the two wave isometries separately and assumes no equality of their ranges.

### Leading detector probabilities

For bounded square-integrable \(V\) and a probe \(x\), `Localizer.deficit_limit` proves that \(\|x\|^2-\|S(cV)x\|^2=o(c^2)\) without assuming surjectivity. For a normalized probe, `survival_loss_limit` gives
\[
 \lim_{c\to0}\frac{1-|\langle x,S(cV)x\rangle|^2}{c^2}
   =\|Ax\|^2-|\langle x,Ax\rangle|^2 .
\]
More generally `absent_limit` yields \(\|Q S(cV)x\|^2/c^2\to\|QAx\|^2\) for any bounded linear readout \(Q\) with \(Qx=0\). In particular `empty_velocity_uniform` proves that
\[
 \frac{\nu_{S(cV)x}(E)}{c^2}\longrightarrow\nu_{Ax}(E)
\]
uniformly over Borel events with \(\nu_x(E)=0\), where \(\nu\) denotes `velocityLaw`. The coefficient can vanish, for example when \(E\) is a null event for every state.

If \(V\) is also integrable, `empty_flight_uniform` gives this law for the position readout \(q/t\) on the interacting trajectory prepared with the incoming wave operator. `empty_sector_uniform` specializes to a fixed position sector. For any accuracy, first choose the coupling sufficiently small and nonzero, then take time sufficiently large at that coupling. The time threshold is uniform over initially empty events and may depend on the coupling.

## Coulomb scattering with the Dollard phase

For the closed `QM.Coulomb.hamiltonian A` on three-dimensional space, `Dollard.wave A d` constructs the two modified wave operators as complex-linear isometries on the **whole** free Hilbert space. The atomic mass and Coulomb coupling come from `A : HydrogenAtom 3`. The action scale is Physlib's \(\hbar\), the same one used by the atomic kinetic operator. The sign of \(k\) is unrestricted. The potential is \(V(q)=-k/\|q\|\). Write \(s=\sigma t\) for \(t>0\), where \(\sigma=+1\) is outgoing and \(\sigma=-1\) incoming. In the cyclic Fourier convention the velocity is \(v(\xi)=2\pi\hbar\xi/m\). Define the frequency multiplier
\[
 M(r)u(\xi)=\exp\!\left(-\frac{i}{\hbar}r V(v(\xi))\right)u(\xi).
\]
`Dollard.reference_frequency` and `Dollard.converges` use
\[
 U_D(s)=U_0(s)\mathcal F^{-1}M(\sigma\log t)\mathcal F,\qquad
 W^D_\sigma=\operatorname{s-lim}_{t\to\infty} U(-s) U_D(s).
\]
Here \(U\) is the exact Coulomb propagator. Time is expressed in units for which the phase vanishes at \(t=1\). `Dollard.asymptotic` gives \(\|U(s)W^D_\sigma x-U_D(s)x\|\to0\). `Dollard.asymptote_iff` identifies the unique interacting initial vector with that asymptote.

The proof uses the signed free propagation formula above. For \(a=1/((2\pi\hbar/m)s)\), first insert the correcting phase \(e^{-i\pi a\|q\|^2}\) immediately before \(U_0(s)\). This leaves exactly the dilation and final phase denoted by `screen`. On that screen the ray potential acts as \(tV(q)\), by `Dollard.potential_screen`. Differentiating \(M(\sigma\log t)\) cancels the physical potential exactly. `Dollard.Test.trajectory_derivative` establishes this cancellation on the operator domain, using `QM.Coulomb.kinetic_eq_free` and `QM.Coulomb.domain_eq_kinetic`.

The dense tests are inverse Fourier transforms of compact smooth amplitudes supported away from the origin. The excluded singleton is null. `Test.laplacian_interpolation` shows that the conjugated Laplacian is quadratic in the phase parameter. Its three values at \(0,1,-1\) give a fixed norm bound. The remaining comparison derivative has norm at most \(C_x(1+\log^2 t)/t^2\). `Dollard.Test.wave_error` includes both this tail integral and the cost of removing the inserted phase,
\[
 \|W^D_\sigma x-U(-s)U_D(s)x\|\le
 C_x\,\frac{2\log^2 t+2\log t+4}{t}\quad(t>0).
\]
The constant is `Test.cost`, defined from the three derivative norms and the velocity scale. This error estimate is for the test family. Strong convergence extends by isometry to every input. The completeness argument below identifies the range exactly.

### The ordinary comparison fails

If \(k\ne0\), `Dollard.ordinary_iff` gives a sharp obstruction in either direction,
\[
 \lim_{t\to+\infty} U(-s)U_0(s)x\ \text{exists in norm}
 \quad\Longleftrightarrow\quad x=0 .
\]
`Dollard.ordinary_close` approximates the ordinary comparison by \(W^D_\sigma \mathcal F^{-1} M(-\sigma\log t)\mathcal F x\). This uses a new estimate for the cost of a test whose phase depends on \(t\). Rescaling \(t\) by \(e^{-\sigma r}\) changes the multiplier parameter by \(r\). A limit would therefore force \(\mathcal F x\) to be invariant under every \(M(r)\). For nonzero coupling the generator is nonzero almost everywhere, which forces \(x=0\).

### Energy distributions and change of phase

`Dollard.intertwines` proves \(U(r)W^D_\sigma=W^D_\sigma U_0(r)\) for every real time \(r\). `domain_iff`, `generator`, `diagonalMeasure` and `event` transport the exact operator domain, Hamiltonian action, energy measures and spectral projections. Each `scatteringSpace` is closed and invariant under evolution and spectral projections. Its energy measures are absolutely continuous and supported on nonnegative energies. `eigen_orthogonal` gives orthogonality to every bound state. For \(k>0\), `not_surjective` uses the hydrogen ground state to exclude surjectivity onto the whole Hilbert space.

The logarithm in `Dollard.energyReference_frequency` is \(\log(2Et/\hbar)\) with \(E=|2\pi\hbar\xi|^2/(2m)\). `energy_converges` constructs the wave operator in this convention. It equals \(W^D_\sigma\) composed on the right with the fixed free multiplier
\[
 \exp\!\left(-i\sigma V(v(\xi))\log(2E/\hbar)/\hbar\right).
\]
`energyWave_range` and `offset_velocityLaw` show that this change leaves the respective ranges and the free velocity law unchanged.

### Asymptotic completeness for every Coulomb coupling

`Dollard.complete` proves the operator identity
\[
  W^D_\sigma (W^D_\sigma)^* = 1_{[0,\infty)}(H)
\]
for each time direction and every real \(k\). Together with `back_apply` this identifies the free Hilbert space unitarily with the full continuum subspace. `scatteringSpace_eq_ac` characterizes the range by absolute continuity of the energy measure. `surjective_iff` proves that the map is onto the entire physical Hilbert space exactly for \(k\le0\). For an attractive atom the omitted subspace consists of its negative-energy bound states. `ranges_equal` and `S_unitary` give a unitary scattering matrix, and `S_reconstruct` proves \(W^D_+ S_D x=W^D_-x\) for every incoming packet.

The completeness argument has five steps.

1. Choose a real \(E_*=-|E_{\rm Ry}|-1\) below both spectra and fix a homogeneous harmonic polynomial \(P_\ell\). Set \(a=\hbar^2/(2m)\), \(\kappa=\sqrt{-E_*/a}\), \(k_j=2a\kappa(j+\ell+1)\) and
   \[
   \phi_j(q)=e^{-\kappa r}P_\ell(q)L_j^{2\ell+1}(2\kappa r),\qquad r=\|q\|.
   \]
   Changing the coupling to \(k_j\) makes \(\phi_j\) an exact eigenvector at \(E_*\). `sturm_resolvent` proves \((E_*-H)\phi_j=(k-k_j)\phi_j/r\) and \((E_*-K)\phi_j=-k_j\phi_j/r\) on the common domain. Neither coefficient vanishes.
2. Take the closed span of the \(\phi_j/r\) for this fixed \(P_\ell\). Each resolvent sends \(\phi_j/r\) to a nonzero scalar times \(\phi_j\). Triangularity of the Laguerre polynomials generates all radial powers, so one vector \(\phi_0/r\) suffices to generate the channel. See `PartialWave.cyclic`, `free_cyclic`, `invariant` and `free_invariant`. Reflection in this closed subspace commutes with both real resolvents, hence with both Hamiltonians on their domains. The Dollard modifier is a bounded Borel function of free energy at each fixed parameter. Thus the propagators, spectral projections and wave operators all preserve the channel.
3. For every nonzero \(\phi_j\), `Particle.free_dominates` and `PartialWave.dominates` prove that the energy measure of \(W^D_\sigma\phi_j\) dominates Lebesgue measure on the nonnegative ray in the sense of absolute continuity. Exponential integrability makes the Fourier transform analytic along each radial line. Fubini selects a line on which a nonzero amplitude has only isolated zeros and a putative null energy event has zero Fourier weight. The map \(r\mapsto r^2 E(\xi)\) on that line takes null sets to null sets and covers the nonnegative ray.
4. Both \(W^D_\sigma\phi_j\) and \(1_{[0,\infty)}(H)\phi_j\) are in the same cyclic resolvent subspace. `QM.Coulomb.continuum_ac` and step 3 give absolute continuity of the latter measure with respect to the former. `QM.Spectral.resolvent_cyclic_mem` places the continuum component in the closed span of the spectral projections of \(W^D_\sigma\phi_j\). This span lies in the wave range.
5. `PartialWave.total` uses harmonic decomposition and the exponential moment theorem to show that the original \(\phi_j\), with all angular polynomials and radial indices, are total in ordinary \(L^2(\mathbb R^3)\). The wave range is closed, so it contains the entire continuum. The spectral intertwining already puts that range inside the continuum.

The argument does not require pre-existing continuum eigenfunctions or a plane-wave normalization convention.

### Measuring the Coulomb asymptote

For \(y=W^D_\sigma x\), `Dollard.flight_uniform` proves
\[
 \Pr_{U(s)y}(q/s\in B)\longrightarrow
 \nu_x(B)=\int_{v(\xi)\in B}|\mathcal F x(\xi)|^2\,d\xi
\]
uniformly over all Borel sets \(B\) as \(t\to+\infty\). This denotes a probability when \(\|x\|=1\), and an unnormalized weight otherwise. `Test.flight_error` bounds the absolute error by \(2\|x\|C_x(\log^2t+2\log t+3)/t\) on the test family. `energyWave_flight` gives the same law for the energy-dependent phase convention. The proof first estimates the distance to the comparison screen. Its pointwise phase disappears upon taking the squared modulus.

When the detector is propagated back to the preparation time, `velocity_strong` proves convergence of the branch vector to \(W^D_\sigma Q_v(B)x\), where \(Q_v\) is the free velocity projection. `velocity_select` gives convergence after normalization for a positive limiting weight. `flight_energy_strong` identifies the limit for \(m\|q/s\|^2/2\) with the actual interacting energy projection.

`Dollard.S` defines \(S_D=(W^D_+)^*W^D_-\). It commutes with free time translation and every energy projection. `S_flight_iff` shows that the outgoing velocity law of \(S_D x\) predicts all late position events for the incoming state \(W^D_-x\) exactly when that state belongs to the outgoing range. `S_defect` gives the squared norm lost if one projects onto that range. In the energy-dependent convention `energyS_apply` applies the same fixed offset of parameter \(-1\) on both sides of \(S_D\).

### An aperture growing with time

For any prepared state \(y\), set \(x=(W^D_\sigma)^* y\). Completeness gives \(W^D_\sigma x=1_{[0,\infty)}(H)y\). The bound part can be any negative-energy superposition. Choose a radius \(R(t)\to\infty\) with \(R(t)/t\to0\). `aperture_bound` and `aperture_continuum` prove that the inner and outer detector branches converge in norm to the corresponding evolving spectral components. The inner region is the open ball of radius \(R(t)\). The outer region includes its boundary.

`gated_strong` and `gated_flight` implement a single position test accepting \(\|q\|\ge R(t)\) and \(q/s\in B\). Its limiting weight is \(\nu_x(B)\), including for \(B\) containing zero. Rejecting the inner region removes the bound contribution. The proof combines `QM.Coulomb.bound_tight` with `Dollard.sublinear_escape`, which requires no velocity gap.

`aperture_strong` proves that the inner projection, propagated back to preparation time, converges strongly to the negative-energy projection on the **whole** Hilbert space. `aperture_weight` and `ionization` recover the two spectral weights from this one moving aperture. `S_back` relates the incoming and outgoing free amplitudes for any preparation. For a purely incoming scattering state, `S_probability`, `S_flight_uniform` and `S_velocity_strong` give normalized outgoing probabilities and convergence of the selected branches. `energyS_unitary` handles the energy-dependent phase convention.

### Keeping the central particles

For every normalized \(y\), `Dollard.weak_flight` proves weak convergence of probability measures,
\[
 \operatorname{Law}_{U(s)y}(q/s)
 \Longrightarrow
 \nu_{(W^D_\sigma)^* y}
   +\|1_{(-\infty,0)}(H)y\|^2\delta_0.
\]
Thus every bounded continuous test function of \(q/s\) has the stated limiting expectation. `event_limit` gives convergence for every Borel event whose boundary avoids zero. The continuum contribution assigns zero weight to the singleton \(\{0\}\). At every finite nonzero time the observed position law also gives this singleton weight zero. The weak limit can give it positive mass because the bound particles remain spatially localized as the scale \(|s|\) increases. `terminalMeasure_zero` identifies the atom exactly, and `setwise_iff` proves that convergence on all measurable events holds if and only if the bound component vanishes.

### Scattering in one angular channel

For a fixed harmonic homogeneous polynomial \(P_\ell\), `Dollard.PartialWave.phase_fourier` proves the existence of a single Borel function \(p\) with \(|p|=1\) so that for every \(x\) in its radial channel,
\[
 \mathcal F(S_D x)(\xi)=p(E(\xi))\,\mathcal F x(\xi)
 \quad\text{almost everywhere}.
\]
`momentum_invariant` and `velocityLaw_invariant` immediately give equality of the full incoming and outgoing momentum and velocity distributions. This statement concerns one angular channel. Relative phases can change the angular distribution of a superposition. The proof uses the cyclic resolvent vector, commutation with energy events and `Particle.fourier_multiplier_ae` for the free Hamiltonian.

In the stationary convention the physical wave number is \(\rho=2\pi\|\xi\|\), \(E=a\rho^2\), and `Dollard.sommerfeld` is \(\eta=-k/(2a\rho)=-mk/(\hbar^2\rho)\). The negative sign corresponds to the potential \(-k/r\). On a free ray, \(2\rho r=4Et/\hbar\). Thus the stationary Gamma ratio converted to the \(\log t\) convention is the unimodular Borel function
\[
  \mathrm{partialPhase}(\ell,E)
   =\exp[-2i\eta\log(4E/\hbar)]\,
     \frac{\Gamma(\ell+1+i\eta)}{\Gamma(\ell+1-i\eta)} .
\]
The wave-number formulas here use \(E>0\). The point \(\xi=0\) is null for every free packet. See [the stationary convention in chapter 13](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L357-L387).

`PartialWave.phase_criterion` reduces identification of the physical multiplier to a single comparison of \(\mathcal F(W^D_\sigma)^*\) on \(u_\kappa=e^{-\kappa r}P_\ell/r\). In `Dollard.Laplace` the family \(u_z\) is holomorphic on \(\operatorname{Re} z>0\), with derivative \(-\phi_z=-e^{-zr}P_\ell\) in Hilbert norm. For \(x>0\), `real_eigen` works on the actual graph domain. `transform_real` gives
\[
  (E+a x^2)\,\mathcal V\phi_x
    =(2ax(\ell+1)-k_\mathcal V)\,\mathcal V u_x
\]
for each distorted transform (\(k_\mathcal V=k\)) and for the ordinary Fourier transform (\(k_\mathcal V=0\)). The remaining steps determine the phase from this equation and the large-time comparison.

The integrating factor for this equation, with \(\eta_\mathcal V=-k_\mathcal V/(2a\rho)\) and \(n=\ell+1\), is
\[
 D(z,\rho)=(z-i\rho)^{n-i\eta_\mathcal V}(z+i\rho)^{n+i\eta_\mathcal V}.
\]
Both bases lie in the open right half-plane. `Laplace.on_ray` and `packet_transform` prove, almost everywhere in \(\xi\) for each such \(z\),
\[
 \mathcal V u_z=\frac{C_\mathcal V(\xi)}{D(z,\rho)},\qquad
 \mathcal V \phi_z=C_\mathcal V(\xi)\frac{D'(z,\rho)}{D(z,\rho)^2},\qquad
 C_\mathcal V=D(\kappa,\rho)\mathcal V u_\kappa .
\]
The proof differentiates the product \(D(z,\rho)\mathcal V u_z\) in Hilbert norm on a compact annulus. Its derivative vanishes on the positive real axis, so analytic continuation gives constancy throughout the half-plane. Countably many annuli exhaust the nonzero frequencies.

The next step uses wave packets in \(L^2\), with a continuous triangular function \(g\) supported in a compact positive wave-number interval. At \(t>0\) let
\[
 B_{\sigma,t} =
  t^{-n}\int_{\mathbb R} g(p)
   e^{-i\sigma(ap^2t/\hbar+\eta(p)\log t)}\phi_{1/t-i\sigma p}\,dp .
\]
`launch_transform` evaluates each spectral transform by an ordinary scalar integral. `integral_l2_ae` justifies this exchange when the representative of an \(L^2\) class has a different exceptional set for each parameter.

Set \(v=2a\rho/\hbar\), \(b=n+i\sigma\eta_\mathcal V\), \(c=n-i\sigma\eta_\mathcal V\). `Laplace.compensated_limit` evaluates the scalar factor multiplying \(C_\mathcal V\) after phase compensation. The full pointwise limit has the form
\[
 e^{i\sigma(Et/\hbar+(\eta-\eta_\mathcal V)\log t)}
   \mathcal V B_{\sigma,t}
 \longrightarrow
 C_\mathcal V\, 2\pi g(\rho)e^{-v}
   \frac{(-2i\sigma\rho)^{-c} v^b}{\Gamma(b)}.
\]
Here the transforms at later times use the specific scalar representatives supplied by `launch_transform`. For the free transform the extra logarithm removes the Dollard phase. The interacting transform uses only the kinetic phase.

Under \(p=\rho-\sigma s/t\) one factor is exactly \((1+is)/t\). `scaled_bound` supplies a majorant proportional to \(1/(1+s^2)\), also for \(\ell=0\). `integral_free_bound` controls the frequency dependence of the free estimate. The identity
\[
 \int_{\mathbb R} e^{ivs}(1+is)^{-b-1}\,ds
   =2\pi\,v^b e^{-v}/\Gamma(b+1),\qquad v>0,\quad\operatorname{Re} b\ge1,
\]
is proved in `pole_integral` by complex continuation of the Gamma integral followed by Fourier inversion.

### The time-dependent phase shifts

`Laplace.match_band` proves equality of the two limiting amplitudes on each band. First undo the modified free evolution of \(B_{\sigma,t}\). The uniform free estimate yields convergence in Hilbert norm. Applying the time-dependent comparison to this converging vector gives the corresponding interacting limit since every comparison is an isometry. Applying \(\mathcal F(W^D_\sigma)^*\) and taking a subsequence now identifies the almost-everywhere limit of the distorted transform. The two limits above must coincide.

`Laplace.amplitude_jump` removes the band by countable exhaustion of positive frequencies. The proof cancels only explicit nonzero scalar factors. It never divides by a wave function. Taking the ratio of the incoming and outgoing factors, `Laplace.jump_relation` uses
\[
 \log(-2i\rho)+\log(2i\rho)=2\log(2\rho)
\]
with the principal logarithm. `PartialWave.S_eq` and `S_fourier_explicit` conclude that the scattering operator acts by `partialPhase` on the **entire** harmonic channel. This applies to attractive, repulsive and zero coupling.

More generally, `scaledWave_converges` constructs both strong limits for the logarithm \(\log(cEt/\hbar)\) with \(c>0\). `PartialWave.scaledS_fourier` gives the exact multiplier
\[
  e^{-2i\eta\log(4/c)}\frac{\Gamma(\ell+1+i\eta)}{\Gamma(\ell+1-i\eta)} .
\]
The value \(c=2\) is the earlier `energyS` convention. The value \(c=4\) gives `stationaryS`. Its multiplier in `PartialWave.stationaryS_fourier` is exactly `QM.Rutherford.partialS`. `scaledS_velocityLaw` proves that changing the logarithm leaves the outgoing velocity law unchanged for arbitrary superpositions. `stationaryS_flight` measures this law by moving position detectors on the actual Coulomb evolution.

The phase conventions and the stationary angular formulas are discussed further in [Rutherford scattering](Rutherford.md).

## Angular packets and detector errors

Let \(P_\ell\) be a real homogeneous harmonic polynomial on \(\mathbb R^3\). `PartialWave.radial_mem` and `radial_frequency_mem` put every square-integrable Borel radial multiple of \(P_\ell\) in its channel in either representation. The proof uses uniqueness of radial characteristic functions and density of exponential profiles. To prove orthogonality across degrees, `packet_orthogonal` redistributes two exponential decay rates while keeping their sum fixed. The inner product is unchanged, and the two resulting packets solve a single auxiliary Coulomb eigenproblem at distinct energies.

In `QM.WaveOperators.Dollard.Angular`, `sector A ℓ` combines all magnetic modes of degree \(\ell\). `decompose` is a unitary map onto the Hilbert direct sum of these closed sectors. `component_independent` proves the projections are independent of the atomic parameters. Write \(x_\ell\) for `component A ℓ x` and \(s_\ell(\eta)\) for `QM.Rutherford.partialS η ℓ`. For every incoming \(x\in L^2\), `parseval`, `scattered_expansion` and `angular_probability` give
\[
 \|x\|^2=\sum_{\ell\ge0}\|x_\ell\|^2,\qquad
 \widehat{Sx}=\sum_{\ell\ge0}s_\ell(\eta)\widehat{x_\ell},
 \qquad \|(Sx)_\ell\|^2=\|x_\ell\|^2.
\]
Here \(S\) is `stationaryS` and the amplitude series converges in \(L^2\). For finite superpositions `finite_packet` gives the formula almost everywhere. For integer \(s\ge1\), the hypothesis `Sobolev A s x` means
\[
 M_s=\sum_{\ell\ge0}(\ell+1)^{2s}\|x_\ell\|^2<\infty.
\]
It gives absolute convergence of the amplitude series almost everywhere by `scattered_absolute_ae`. Both the hypothesis and the moment are preserved by \(S\).

For a Borel velocity aperture \(B\), `truncated` computes
\[
 p_N(B)=\int_{\{\xi:(2\pi\hbar/m)\xi\in B\}}
    \left|\sum_{\ell<N}s_\ell(\eta(\xi))\widehat{x_\ell}(\xi)\right|^2\,d\xi .
\]
The squared modulus retains the interference terms. For normalized packets `readout` is the exact outgoing probability \(p(B)\). `truncated_sobolev_error` gives \(|p(B)-p_N(B)|\le 2\|x\|\sqrt{M_s}/(N+1)^s\). Even without regularity, `observation_approximation` proves that for every \(\varepsilon>0\) there are \(T>0\) and \(K\) such that
\[
 \left| \Pr_{\,e^{-itH/\hbar}W_-x}\{q/t\in B\}-p_N(B)\right|<\varepsilon
 \qquad(t\ge T,\;N\ge K)
\]
simultaneously for all Borel \(B\). The incoming wave \(W_-\) uses the stationary logarithm. The same result holds for unnormalized inputs as an estimate on finite measures of total mass \(\|x\|^2\). The thresholds can depend on \(x\).

## Source notes

* TBT, [*Lecture Notes on Scattering Theory*, chapter 3, lines 644–706](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch03_ScatteringOperator_1P.tex#L644-L706), covers Cook's criterion, extension from a dense family and translated Gaussians for square-integrable potentials. The notes use \(+\) for incoming. [Chapter 10, lines 320–366](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch10_BornSeries.tex#L320-L366) presents the interaction-picture first Born term with \(\hbar=1\). The explicit error estimate and two-packet test above are derived here.

* TBT, [chapter 13, lines 119–146](https://github.com/tianbaiting/scatteringTheory/blob/e4e9bdb591b51e66c6e046bf8aecfe4cac8e4d5d/note_latex/note/ch13_Coulomb.tex#L119-L146), gives the energy-dependent logarithm and states existence and isometry. In that notation \(e_1e_2=-k\) and \(\eta=m e_1e_2/(\hbar |p|)\). Lines 138 and 140 use different signs for the time direction. Here \(\sigma\) always denotes the sign of the physical time. The proof of existence above is derived in Lean.

* The cached TeX record [arXiv 2609.07464, lines 1309–1323](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/209630/source0.tex#L1309-L1323) states the same strong-limit convention with \(\hbar=1\) for a two-dimensional electromagnetic model. Its stronger conclusions concern a different pair of Hamiltonians.
* [Scattering Theory 1, Supplement, proposition S3.3](https://github.com/SHAOZHEN545/scattering-theory-for-ultracold/blob/9a71693893ab64e645255055ac894ee2c0e8580f/Scattering%20theory%20notes/Scattering%20Theory%201%20Supplement%20-%20Proofs%20and%20Derivations.md#L398-L442) is a secondary exposition of Cook's sufficient condition. Its superscript \(+\) labels the incoming convention. Lean uses the direction of the time limit to name the operator.
* J. M. Cook, *Convergence to the Møller wave-matrix* (1957), is the classical reference. The proof here uses the Hilbert-space improper-integral theorem in Mathlib. The concrete three-dimensional application is derived in the modules above.
