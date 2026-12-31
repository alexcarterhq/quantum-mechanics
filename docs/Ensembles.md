# Mixed states and energy measurements

If you drop terms from an ensemble without renormalizing it, the trace-norm
error equals the probability you discarded. This gives an error bound for
every bounded observable.

Import [`QM.Ensemble.EnergyLaw`](../QM/Ensemble/EnergyLaw.lean). The proofs
allow complex Hilbert spaces of any dimension. We use the trace norm
\(\|T\|_1=\mathrm{Tr}\sqrt{T^\dagger T}\). The trace distance between two
states is \(1/2\) times the trace norm of their difference.

## What is lost when an ensemble is truncated?

Suppose a preparation produces a unit vector \(x_i\) with probability \(p_i\). The vectors may overlap. [Mixture](../QM/Ensemble/Mixture.lean) constructs
\[
\rho=\sum_i p_i|x_i\rangle\langle x_i|
\]
as a positive trace-class operator of trace one. The series converges in trace norm. Theorem `state_born` proves the law of total probability for every quantum effect.

Keep the terms in a finite set \(F\), without renormalizing, and call their sum \(\rho_F\). Since \(\rho-\rho_F\) is positive, [Truncation](../QM/Ensemble/Truncation.lean) gives
\[
\|\rho-\rho_F\|_1 = 1-\sum_{i\in F}p_i,\qquad
|\mathrm{Tr}(A\rho)-\mathrm{Tr}(A\rho_F)|\le
\|A\|\left(1-\sum_{i\in F}p_i\right).
\]
For an unbounded energy observable, even a state with very little weight can change the mean energy by an arbitrarily large amount.

## Recover an ensemble from a density operator

[Decomposition](../QM/Ensemble/Decomposition.lean) starts with a density operator and an arbitrary Hilbert basis \(b_i\). Take the vectors \(v_i=\sqrt{\rho}\,b_i\). Their squared norms sum to one. Give \(v_i/\|v_i\|\) the probability \(\|v_i\|^2\). For a zero column the definition uses \(b_i\) with weight zero. Theorem `decomposition` recovers the original operator in trace norm.

[Law](../QM/Ensemble/Law.lean) uses this construction to produce a countably additive probability measure for any weakly countably additive projection-valued measure \(P\). For measurable \(S\), `law_real` proves \(\mu_\rho(S)=\operatorname{Re}\mathrm{Tr}(P(S)\rho)\). This identity removes the choice of basis. The law exists even when its first moment is infinite.

## Thermal equilibrium

Let \(H b_i=E_i b_i\) in a complete energy basis. Put \(Z(\beta)=\sum_i e^{-\beta E_i}\). The assumption `Summable (boltzmann B β)` is essential. A totalized infinite sum in Lean can return zero when a series diverges.

* [Heat](../QM/Ensemble/Heat.lean) constructs the positive trace-class heat operator, identifies its trace and proves multiplication adds inverse temperatures whenever both sums converge.
* [Gibbs](../QM/Ensemble/Gibbs.lean) normalizes it for a nonempty basis and proves stationarity. The purity is \(Z(2\beta)/Z(\beta)^2\).
* [EnergyLaw](../QM/Ensemble/EnergyLaw.lean) computes the measure \(\sum_i p_i\delta_{E_i}\), where \(p_i=e^{-\beta E_i}/Z(\beta)\). Repeated energies receive the sum over the whole degenerate eigenspace. The expectation of a real function \(f\) exists precisely when \(\sum_i p_i|f(E_i)|\) converges. Theorem `gibbs_integral` evaluates it from the corresponding signed series.

These statements require a discrete complete eigenbasis for the thermal calculation. The preceding measurement law also applies to continuous spectra. See [Thermal states](Thermal.md) for finite-dimensional entropy and free energy, and [Open systems](Lindblad.md) for dissipative evolution.

## Distinguishing two diagonal states

[Distance](../QM/Ensemble/Distance.lean) proves \(\|\rho_p-\rho_q\|_1=\sum_i|p_i-q_i|\) in a common eigenbasis. In particular the trace distance to a single occupied mode \(j\) is \(1-p_j\).

For the [Planck oscillator](Planck.md) put \(r=e^{-\beta\hbar\omega}\). [Oscillator](../QM/Ensemble/Oscillator.lean) identifies its measured energy distribution, mean and variance. Keeping the first \(N\) terms without renormalizing gives trace-norm error \(r^N\). The normalized ground state alone has trace distance \(r\) from the thermal state. Thus the full density operator approaches the ground state in trace norm as the temperature falls to zero.

For example, choose \(\beta\hbar\omega=\log 2\). The probability of the second excited state is \(1/8\), the mean energy is \(3\hbar\omega/2\), and the first five terms capture \(31/32\) of the mass. [The Lean examples](../tests/Predictions.lean) check all three values.

## Why the hot limit is different

For the same oscillator the [largest population](../QM/Ensemble/HighTemperature.lean) is \(1-r\), equal to the operator norm. The purity is \((1-r)/(1+r)\). Both tend to zero as \(T\to\infty\). At every positive finite temperature the trace norm remains one. A limit in trace norm would also be the operator-norm limit, namely zero, contradicting convergence of the norms. Theorem `oscillator_no_hot_limit` makes this obstruction explicit.
