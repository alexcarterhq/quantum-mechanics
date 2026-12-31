# Finite quantum thermodynamics

Import [`QM.Thermal`](../QM/Thermal.lean). The main namespace is
`QM.Thermal`. A Hamiltonian `H : HermitianMat d ℂ` can be any finite
Hermitian matrix on a nonempty basis. A trial state `ρ : MState d`
is a positive semidefinite matrix of trace one. It may have zero
eigenvalues and need not commute with $H$.

Temperatures use $\beta=1/(k_B T)$, so $\beta E$ is dimensionless.
`Sᵥₙ` is the dimensionless von Neumann entropy with natural logarithms.
Physical entropy is $k_B S_\mathrm{vN}$. A finite state space also
allows $\beta=0$ and negative $\beta$. Identities involving division
by $\beta$ specify their domain.

## The canonical state

[`gibbs_matrix`](../QM/Thermal/Gibbs.lean), `partition_sum` and
`log_gibbs` give the matrix, its normalizing factor and its logarithm.

$$
\sigma_\beta=\frac{e^{-\beta H}}{Z(\beta)},\qquad
Z(\beta)=\sum_i e^{-\beta E_i},\qquad
\log\sigma_\beta=-\beta H-(\log Z)I.
$$

`partition_pos` and `gibbs_posDef` prove strict positivity of the
normalizing factor and positive definiteness of the state.
`gibbs_commute` shows that $H$ commutes with $\sigma_\beta$.
[`eigenProjector_mul` and `eigenProjector_sum`](../QM/Thermal/Spectral.lean)
prove orthogonality and completeness of the chosen rank-one energy
projections. `gibbs_probability` gives each resolved outcome weight
$p_i=e^{-\beta E_i}/Z$. The sum counts the multiplicity of each energy.
`gibbs_expectation` computes the expectation of an arbitrary real
function of $H$.

## Free energy and the cost of leaving equilibrium

[`entropy_tangent`](../QM/Thermal/Tangent.lean) proves the scalar inequality

$$
x(\log x-\log y)-x+y\ \ge\ \tfrac12(x-y)^2
\qquad(0\le x\le1,\ 0<y\le1)
$$

with $0\log 0=0$. [`inner_cfc_pair`](../QM/Thermal/Spectral.lean)
uses overlaps of the eigenprojections of two distinct matrices.
The weights are nonnegative with all row and column sums equal to one.
[`unsupported_overlap`](../QM/Thermal/Klein.lean) handles the zero
eigenvalues on the right under the support condition. When support
inclusion fails, `qRelativeEnt` takes the value $+\infty$.
`klein` and `relative_zero_iff` prove for all finite density matrices

$$
D(\rho\Vert\sigma)\ \ge\ \tfrac12\|\rho-\sigma\|_{\mathrm{HS}}^2,
\qquad D(\rho\Vert\sigma)=0\ \Longleftrightarrow\ \rho=\sigma .
$$

The norm is the Hilbert–Schmidt norm, induced by
$\langle A,B\rangle=\mathrm{Tr}(AB)$ on Hermitian matrices.
For $\beta\ne0$ write $F_\beta(\rho)=\mathrm{Tr}(\rho H)-S_\mathrm{vN}(\rho)/\beta$.
[`relative_freeEnergy` and `freeEnergy_stability`](../QM/Thermal/Variational.lean)
identify the exact gap and bound it.

$$
\beta\,[F_\beta(\rho)-F_\beta(\sigma_\beta)]
=D(\rho\Vert\sigma_\beta)
\ \ge\ \tfrac12\|\rho-\sigma_\beta\|_{\mathrm{HS}}^2 .
$$

| Hypothesis | Lean conclusion |
| --- | --- |
| $\beta>0$ | `freeEnergy_minimum` and `unique_minimizer` prove unique minimization. `freeEnergy_gibbs` gives the value $-\log Z/\beta$. |
| $\beta<0$ | `freeEnergy_maximum` and `freeEnergy_eq_iff` reverse the direction and retain uniqueness. |
| Any real $\beta$ | `massieu_maximum` and `massieu_eq_iff` uniquely maximize $S_\mathrm{vN}-\beta U$ at $\log Z$. |
| Same mean energy as $\sigma_\beta$ | `entropy_maximum` and `entropy_maximum_eq_iff` prove that $\sigma_\beta$ uniquely maximizes entropy. |
| $\beta=0$ | `gibbs_zero` and `entropy_dimension_eq_iff` characterize the uniform state by its entropy $\log d$. |

## Fluctuations and temperature limits

[`log_partition_deriv`, `log_partition_second` and `internalEnergy_deriv`](../QM/Thermal/Fluctuation.lean)
derive the finite-temperature fluctuation relations for fixed $H$.

$$
U=-\partial_\beta\log Z,\qquad
\partial_\beta^2\log Z=-\partial_\beta U
=\mathrm{Tr}(\sigma_\beta H^2)-U^2=\operatorname{Var}_\beta H.
$$

At fixed positive $k_B,T$,
[`heatCapacity_fluctuation`, `entropyAt_deriv` and `helmholtzAt_deriv`](../QM/Thermal/Temperature.lean)
prove
$C=\partial_TU=\operatorname{Var}_\beta H/(k_B T^2)$,
$\partial_T S=C/T$ and $\partial_T F=-S$.
`heatCapacity_pos` gives strict positivity whenever $H$ is not scalar.

Let $E_0$ be the minimum eigenvalue, $P_0$ its complete spectral
projection and $g=\mathrm{Tr}(P_0)$. [`groundProjector_energy`](../QM/Thermal/Ground.lean)
proves $HP_0=E_0P_0$. The limits use shifted weights
$e^{-\beta(E_i-E_0)}$, which stay bounded as $\beta\to+\infty$.

| Limit | Density matrix | Physical entropy |
| --- | --- | --- |
| $T\to0^+$ | $P_0/g$ by [`zero_temperature`](../QM/Thermal/Limits.lean) | $k_B\log g$ by `entropy_zero_temperature` |
| $T\to+\infty$ | $I/d$ by `infinite_temperature` | $k_B\log d$ by `entropy_infinite_temperature` |

`energy_cold` and `freeEnergy_cold` both give the limit $E_0$.
A degenerate ground level can leave a nonzero residual entropy.

## Work done by an isolated drive

Take initial and final Hamiltonians $H,K$, an arbitrary unitary $U$ and
an initially canonical state for $H$. Work is positive when supplied to
the system. [`entropy_drive` and `dissipated_work`](../QM/Thermal/Unitary.lean)
show that
$\beta(\langle W\rangle-\Delta F)=
D(U\sigma_HU^\dagger\Vert\sigma_K)$.
`work_bound` gives $\langle W\rangle\ge\Delta F$ at positive temperature.
`work_saturates_iff` characterizes equality by exact final equilibrium.
For a cyclic drive $H=K$, `passive` and `passive_eq_iff` give
$\langle W\rangle\ge0$, with equality exactly when $U$ commutes with $H$.

[`energyMeasurement`](../QM/Thermal/Protocol.lean) is a finite POVM
resolving the energy eigenbasis. `gibbs_branch` computes the projected
state after the initial outcome. `joint_measure` derives the joint law

$$
P_F(i,j)=p_i\,\mathrm{Tr}(UP_iU^\dagger Q_j),\qquad W_{ij}=E_j^K-E_i^H.
$$

`joint_first`, `joint_second` and `joint_normalized` prove the marginals
and normalization. `meanWork_measure` identifies the measured mean with
the change of energy expectation. The reverse experiment uses $K$'s
thermal state and $U^\dagger$. [`jarzynski`, `crooks` and
`work_lower_tail`](../QM/Thermal/Jarzynski.lean) give

$$
\left\langle e^{-\beta W}\right\rangle_F=e^{-\beta\Delta F},\qquad
P_F(W=w)=e^{\beta(w-\Delta F)}P_R(W=-w),
$$

$$
\Pr_F(W\le\Delta F-\varepsilon)\le e^{-\beta\varepsilon}
\quad(\beta>0).
$$

The multiplicative Crooks relation includes zero-probability paths.
`workMass` groups distinct pairs yielding the same work. The
partition-function form `jarzynski_ratio` includes $\beta=0$.

## Grand canonical free fermions

The namespace `QM.Thermal.Fermi` uses the [ordered-mode Fock
representation](Fermion.md). For a one-particle Hamiltonian $A$,
[`lift_shifted`](../QM/Thermal/Fermi.lean) proves
$d\Gamma(A-\mu I)=d\Gamma(A)-\mu N$, with chemical potential $\mu$
in energy units. $A$ can mix the chosen modes. The model has no
interaction or pairing term.

[`selection_rule`, `gibbs_shift` and `trace_balance`](../QM/Thermal/EnergyShift.lean)
show that $[H,C]=EC$ implies $\sigma_\beta C=e^{-\beta E}C\sigma_\beta$.
The canonical anticommutation relations then fix thermal occupation.
[`correlation_kernel`, `transfer_average` and `shifted_kernel`](../QM/Thermal/Correlation.lean)
recover the entire one-body matrix by spectral functional calculus.

$$
M_{ij}=\langle a_j^\dagger a_i\rangle,\qquad
M=f_\beta(A-\mu I),\qquad
f_\beta(x)=\frac{1}{1+e^{\beta x}} .
$$

`grand_mean_number` and `grand_mean_energy` sum $f_\beta(E_i-\mu)$
and $E_i f_\beta(E_i-\mu)$ respectively.
[`grand_partition_product`](../QM/Thermal/GrandPartition.lean) derives

$$
\Xi=\prod_i(1+e^{-\beta(E_i-\mu)}).
$$

The proof compares logarithmic derivatives and fixes the integration
constant by the Fock dimension at $\beta=0$. `grand_log_deriv_mu`
proves $\partial_\mu\log\Xi=\beta\langle N\rangle$.

[`normal_anticommutator`](../QM/Thermal/Strings.lean) and
[`thermal_contraction`](../QM/Thermal/Wick.lean) expand the expectation
of a normal-ordered string in shorter strings. `wick` proves for every
$n$, including zero, and arbitrary orbitals

$$
\left\langle a^\dagger(u_1)\cdots a^\dagger(u_n)
a(v_n)\cdots a(v_1)\right\rangle
=\det\big[\langle a^\dagger(u_i)a(v_j)\rangle\big]_{ij}.
$$

`wick_positive` proves nonnegativity for identical orbital lists.
The order of the annihilators is essential for the determinant sign.

## Checked reading passages

- [Wall, arXiv 1007.1493v2, equations (18)–(19)](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1007.1493v2/rindler5.tex#L168-L176)
  gives the finite thermal density matrix and its logarithm.
- [Casini and Huerta, arXiv 2201.13310, equations (2.24)–(2.25)](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/2201.13310/lectures1.tex#L369-L388)
  relates relative entropy to the free-energy difference.
- [Rangamani and Takayanagi, arXiv 1609.01287, section 2.5](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1609.01287/hee-arxiv-v2.tex#L735-L758)
  discusses trace tangents and positivity. The explicit quadratic
  remainder here follows from the scalar proof for eigenvalues in $[0,1]$.
- [Quantum switch as a thermodynamic resource, equation (2)](https://arxiv.org/pdf/2402.10730v1#page=2)
  defines passivity under unitary drives.
- [Quantum work statistics, journal edition, page 2, equations (2)–(3)](https://doi.org/10.1038/s41598-018-30982-w)
  gives the two-measurement probabilities and work sign.
  [Optimal processes for probabilistic work extraction, journal edition,
  page 2, equation (2)](https://doi.org/10.1038/srep29282)
  uses the opposite extracted-work sign $W_\mathrm{ext}=-W$.
- [Work distribution of quantum fields, section II.3](https://arxiv.org/html/2510.08265v1#S2.SS3.p1)
  describes the finite measurement protocol. Its [cyclic example](https://arxiv.org/html/2510.08265v1#S3.SS1.p6)
  has $\Delta F=0$. The finite proof above also allows unequal endpoints.
- [Solving Free Fermion Problems on a Quantum Computer, equation (3)](https://arxiv.org/html/2409.04550v4#S4.E3)
  gives the thermal one-particle matrix and the occupation convention,
  including the chemical potential.

The scope is finite quantum systems throughout. The field-theory
references supply finite-state passages only. The statements here do
not take a thermodynamic limit or establish a result for quantum fields.
