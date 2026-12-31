# Planck's oscillator and blackbody radiation

The mean energy of a quantum oscillator increases with temperature.
Its heat capacity depends on the variance of the energy.

For angular frequency $\omega>0$, set $\epsilon=\hbar\omega=h\nu$ and
$\beta=(kT)^{-1}$ with $k>0$ and $T>0$. The [Lean proof](../QM/Planck.lean) gives

$$
U(T)=\frac{\epsilon}{2}+\frac{\epsilon}{\exp(\epsilon/(kT))-1},
\qquad
\frac{dU}{dT}=\frac{\operatorname{Var}(E)}{kT^2}>0.
$$

The declarations use the namespace `QM.Planck`. The [self-adjoint
oscillator](../QM/Wave/Oscillator.lean) `Q : QM.Wave.Oscillator` has a
complete Hermite basis in `Q.system`. The lemmas `system_level`,
`eigenvalue_iff` and `eigenspace_simple` identify all the energies
$E_n=(n+1/2)\epsilon$ for $n=0,1,\ldots$. Each eigenspace has dimension one.

```lean
import QM.Planck

#check QM.Planck.summable_iff
#check QM.Planck.planck
#check QM.Planck.planck_total
#check QM.Planck.heatCapacity_fluctuation
#check QM.Planck.entropy_energy
#check QM.Planck.zero_temperature
#check QM.Planck.equipartition
```

The [density operator and energy measurement](Ensembles.md#distinguishing-two-diagonal-states) connect these series to Born probabilities and trace-norm errors.

## What the sums establish

| Proof | Statement |
| --- | --- |
| [Distribution](../QM/Planck/Distribution.lean) | `summable_iff` proves that the Boltzmann series converges exactly for $\beta>0$. With $r=e^{-\beta\epsilon}$, `partition_eq` and `weight_eq` give $Z=e^{-\beta E_0}/(1-r)$ and $p_n=(1-r)r^n$. `weight_hasSum` gives total mass one. |
| [Mean](../QM/Planck/Mean.lean) | `occupation_exp` gives $\bar n=1/(e^{\beta\epsilon}-1)$. `meanEnergy_hasSum` and `meanEnergy_occupation` sum the actual energy expectation $U=\epsilon(\bar n+1/2)$. |
| [Fluctuations](../QM/Planck/Variance.lean) | `occupation_second_moment` and `occupation_variance` sum the two quadratic series. `variance_eq` gives $\operatorname{Var}(E)=\epsilon^2\bar n(1+\bar n)$. `energy_second_moment` proves convergence of the raw second moment. |
| [Temperature](../QM/Planck/Temperature.lean) | `logPartition_deriv` gives $(\log Z)'=-U$ and `meanEnergy_deriv` gives $U'(\beta)=-\operatorname{Var}(E)$. Both differentiate closed expressions after summing. `heatCapacity_fluctuation`, `heatCapacity_pos` and `energyAt_strictMono` give the thermal response. |
| [Entropy](../QM/Planck/Entropy.lean) | `entropy_hasSum` proves convergence of $-\sum_n p_n\log p_n$. `entropy_occupation` gives $S/k=(1+\bar n)\log(1+\bar n)-\bar n\log\bar n$. `entropyAt_deriv`, `helmholtz_partition` and `helmholtzAt_deriv` give $dS/dT=C/T$, $F=-kT\log Z$ and $dF/dT=-S$. |
| [Limits](../QM/Planck/Limits.lean) | As $T\downarrow0$, `ground_weight_cold` at $\beta\to\infty$ gives $p_0\to1$, `zero_temperature` gives $U\to E_0$, and `heatCapacity_zero` and `entropy_zero_temperature` give $C,S\to0$. As $T\to\infty$, `equipartition` and `heatCapacity_hot` give $U/(kT)\to1$ and $C\to k$. `cutoff_hot` proves every fixed finite initial segment loses its mass. |

For a finite calculation retaining $0\le n<N$, the omitted probability and energy are known exactly. The probabilities retain their full-spectrum normalization. `weight_tail`, `weight_cutoff`, `energy_tail` and `meanEnergy_cutoff` give

$$
\sum_{n\ge N}p_n=r^N,
\qquad \sum_{n\ge N}p_n E_n=r^N(U+N\epsilon).
$$

## Reading the historical equations

[Planck's 1914 English edition](Historical.md) uses ordinary frequency $\nu$. The theorem `spacing_eq_frequency` verifies $h=2\pi\hbar$, $\nu=\omega/(2\pi)$ give the same spacing. The [region elements in the historical argument](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7043-L7058) are indexed from 1 and have mean energies $(n-1/2)h\nu$. The modern proof uses the quantum eigenvalues indexed from 0. This explains the shift in the powers of the geometric law in [equations (220)–(221)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7075-L7088).

* [Equation (222)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7098-L7104) is the equilibrium entropy. `entropy_energy` is its one-oscillator form in terms of $U/\epsilon$. `entropyAt` supplies the factor $k$.
* [Section 140](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L7107-L7123) gives the total mean energy of $N$ oscillators. `planck_total` sums $N$ identical expectations with additive energies. The printed equation was unnumbered according to the transcriber at line 7115. The electronic edition supplies (223).
* [Lecture VI of the 1909 lectures](https://github.com/GITenberg/Eight-Lectures-on-Theoretical-PhysicsDelivered-at-Columbia-University-in-1909_39017/blob/db635f2f6f3a839d04be8b66d0d033a9142fb300/39017-t/39017-t.tex#L4094-L4107) uses the thermal term alone. `planck_thermal` subtracts $E_0=\epsilon/2$. The specific intensity in the following display also contains a frequency-dependent mode factor.

To inspect the local editions after [acquisition](Historical.md#read-a-passage), use

```sh
python3 -m sources.notes planck-radiation --path 40030-t.tex --lines L7101
python3 -m sources.notes planck-radiation --path 40030-t.tex --lines L7113
python3 -m sources.notes planck-lectures --path 39017-t.tex --lines L4099
```

## Energy density and emitted power

The [radiation model](../QM/Planck/Radiation.lean) assumes a continuum of plane waves with two transverse polarizations, one mode per unit spatial-frequency volume per polarization per unit physical volume. The wave coordinate $\xi\in\mathbb R^3$ is in cycles per unit length, with $\nu=c\|\xi\|$. For $c,\nu>0$, `modeCount_deriv` differentiates the Euclidean volume

$$
M(\nu)=2\,\mathrm{vol}\{\xi:c\|\xi\|<\nu\}
      =\frac{8\pi\nu^3}{3c^3},
\qquad M'(\nu)=\frac{8\pi\nu^2}{c^3}.
$$

This continuum normalization is a model assumption. [Planck's count](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8872-L8912) uses the volume of a spherical octant to approximate a discrete cavity count and counts independent variables of state. The proof here works directly with volume. It does not establish the finite-cavity lattice limit or derive Maxwell's equations.

Each positive frequency has an explicit oscillator with $\hbar=h/(2\pi)$ and $\omega=2\pi\nu$. The mode energy is the thermal part $U-E_0$. The theorem `modeEnergy_of_spacing` allows any oscillator with the same quantum $h\nu$. Multiplying by $M'(\nu)$ gives [equations (274)–(275)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8106-L8117) in their different units. `planck_radiation` gives the unpolarized energy density and `planck_radiance` gives the specific intensity per polarization in an isotropic field.

$$
u_\nu=\frac{8\pi h\nu^3}{c^3(\exp(h\nu/(kT))-1)},
\qquad K_\nu=\frac{c}{8\pi}u_\nu.
$$

The [frequency limits](../QM/Planck/RadiationLimits.lean) make [sections 158–159](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8199-L8240) precise. As $\nu\downarrow0$, `rayleighJeans_limit` gives ratio one to $8\pi kT\nu^2/c^3$. As $\nu\to\infty$, `wien_limit` gives ratio one to $8\pi h\nu^3 e^{-h\nu/(kT)}/c^3$. The classical extension to all frequencies has cutoff integral $8\pi kT b^3/(3c^3)$ up to frequency $b$. The theorems `ultraviolet_divergence` and `rayleighJeans_not_integrable` prove its divergence.

[Section 160](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8255-L8284) integrates the exponential expansion term by term. The [integral proof](../QM/Planck/Integral.lean) verifies absolute summability of the integral norms. For $a>0$, term $m\ge1$ has integral $6/(ma)^4$. Mathlib's `hasSum_zeta_four` replaces the historical decimal for the series with its exact value. The result `planck_integral` is

$$
\int_0^\infty \frac{x^3}{\exp(ax)-1}\,dx=\frac{\pi^4}{15a^4}.
$$

The [Stefan–Boltzmann proof](../QM/Planck/StefanBoltzmann.lean) distinguishes [energy per volume](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L3591-L3618) from outward power per area. `radiationDensity_integrable` and `stefan_boltzmann_density` give the convergent frequency integral $u$. For isotropic directions, `hemisphereFlux_eq` integrates the projected solid angle $\sin\theta\cos\theta\,d\theta\,d\phi$ over the outgoing hemisphere. This gives the factor $c/4$ in `stefan_boltzmann`.

$$
u=\frac{8\pi^5 k^4}{15c^3h^3}T^4,
\qquad F=\frac{cu}{4}=\sigma T^4,
\qquad \sigma=\frac{2\pi^5 k^4}{15c^2h^3}=\frac{\pi^2 k^4}{60c^2\hbar^3}.
$$

## Why the spectral peaks differ

The variable change $\nu=c/\lambda$ reverses order. [`wavelength_band`](../QM/Planck/Wavelength.lean) proves that for every measurable positive wavelength band, the integral of $u_\lambda=(c/\lambda^2)u_\nu(c/\lambda)$ agrees with the frequency integral over its image. The theorem `planck_wavelength_radiance` recovers [equation (276)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8125-L8141) for one polarization. The absolute Jacobian changes the power of the dimensionless argument from three to five.

| Density maximized | Dimensionless argument | [Unique maximum](../QM/Planck/Displacement.lean) |
| --- | --- | --- |
| Per unit frequency, `frequency_peak` | $x=h\nu/(kT)$ | $\nu_{\max}/T=kx_3/h$ |
| Per unit wavelength, `wavelength_peak` | $x=ch/(kT\lambda)$ | $\lambda_{\max}T=ch/(kx_5)$ |

Here $x_n$ is the unique positive solution of $n(1-e^{-x})=x$. The [shape proof](../QM/Planck/Peaks.lean) proves strict increase of $x^n/(e^x-1)$ up to $x_n$ and strict decrease thereafter for every integer $n>1$. The [certified bounds](../QM/Planck/PeakBounds.lean) use rational Taylor sums and remainder estimates at $x/5$ to establish

$$
2.82143<x_3<2.82144,\qquad 4.96511<x_5<4.96512.
$$

The second interval verifies the rounding in [section 161, equation (289)](https://github.com/GITenberg/The-Theory-of-Heat-Radiation_40030/blob/d386feb0789226efa0e3f73b92ce1069a4914ff0/40030-t/40030-t.tex#L8286-L8312). Planck's symbol $\beta$ there denotes $x_5$, distinct from inverse temperature in the oscillator formulas. `peaks_distinct` proves $\nu_{\max}<c/\lambda_{\max}$.

```sh
python3 -m sources.notes planck-radiation --path 40030-t.tex --lines L8115
python3 -m sources.notes planck-radiation --path 40030-t.tex --lines L8270
python3 -m sources.notes planck-radiation --path 40030-t.tex --lines L8302
```
