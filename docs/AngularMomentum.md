# Angular momentum and spin measurements

For two spins prepared as $|\uparrow\downarrow\rangle$, the total magnetic
number is certainly zero. The total spin is equally likely to be zero or
one. The formalization derives both predictions from the same state in
`TwoHalves.antiparallel`.

Import [`QM.AngularMomentum`](../QM/AngularMomentum.lean) for all the
declarations below. Names are relative to `QM.AngularMomentum`. The operators
use $\hbar=1$. Multiply magnetic readings by $\hbar$ and squared angular
momenta or spin scalar products by $\hbar^2$ to restore physical units.

## From a lowering string to a measurement

The [standard representation](../QM/AngularMomentum/Standard.lean) takes
$n=2j$ as a natural number. Level $a$ runs from $0$ to $n$, with
$m=j-a$. Physlib's algebraic basis $v_a=J_-^a v_0$ has squared length
$a!\,n!/(n-a)!$. `toStandard` converts the normalized complex amplitudes
into coefficients in that basis. `toStandard_ket` identifies a single level,
and `normalized_eq_normVec` checks the agreement with Physlib's real basis.

`standard_Jm_normalized` and `standard_Jp_normalized` give the coefficient
$\sqrt{(a+1)(n-a)}$ between levels $a$ and $a+1$. `standard_Jp_top` and
`standard_Jm_bottom` treat the ends of the string. `standard_Jsq_scalar`
gives $J^2=j(j+1)I$ for every $n$, including spin zero.

`spinZ_spectrum` proves that the only eigenvalues are $j,j-1,\ldots,-j$.
The projections $P_a$ satisfy $P_a^\dagger=P_a$, $P_aP_b=\delta_{ab}P_a$,
$\sum_a P_a=I$ and $J_z=\sum_a m_aP_a$. See `projector_isStarProjection`,
`projector_mul`, `projector_sum` and `spinZ_spectral`. For a unit vector
$\psi$, `weight_eq` and `weight_sum` give $p_a=\|P_a\psi\|^2=|\psi_a|^2$
and total probability one. `repeat_weight` rules out a different outcome
on immediate repetition. `meanZ_expectation` proves the weighted mean
equals the real part of $\langle\psi,J_z\psi\rangle$.

For spin one, `One.state` has amplitudes $(1/2,i/\sqrt{2},1/2)$.
`One.weights` gives probabilities $(1/4,1/2,1/4)$ in descending magnetic
order. `One.mean`, `One.variance` and `One.deviation` give $0$, $1/2$
and $1/\sqrt{2}$ respectively. `One.total_squared` gives the sharp value 2.

## Stern–Gerlach experiments

The [spin-half bridge](../QM/AngularMomentum/Half.lean) identifies Physlib's
$J_x,J_y,J_z$ with half the Pauli operators in [the single-spin model](Spin.md).
`Half.hamiltonian_eq` then gives $H=\hbar\omega J_x$. The projectors used
by `Half.analyzer` are the local ones in [the Bell experiment](Bell.md).

Suppose the preparation points at angle $\theta$ from $+z$ toward $+x$ and
an analyzer points at $\beta$ in the same plane. `Half.prepared_eigenstate`
checks the preparation and `Half.stern_gerlach_up` and
`Half.stern_gerlach_down` give

$$
p(+)=\cos^2((\theta-\beta)/2),\qquad
p(-)=\sin^2((\theta-\beta)/2).
$$

Starting with $+z$, select either output of an $x$ analyzer, then test $-z$.
`Half.crossed_pass` gives $1/2$ through the middle filter.
`Half.crossed_conditional` gives $1/2$ for the final test among those
selected, and `Half.crossed_joint` gives $1/4$ of the prepared beam.

## Adding angular momenta

The [addition module](../QM/AngularMomentum/Addition.lean) takes
$j_1=m/2$ and $j_2=n/2$. `joint_spectrum` characterizes the simultaneous
eigenvalues of total $J^2$ and $J_z$ in both directions. For
$k=0,\ldots,\min(m,n)$, put $J=(m+n-2k)/2$. The list is

$$
\big(J(J+1), J-l\big),\qquad l=0,\ldots,2J.
$$

Every simultaneous eigenvector has a nonzero coordinate in the coupled
basis, fixing both eigenvalues. `zero_pair_spectrum` treats two zero spins.
`spinDot` directly contracts the three Cartesian operator pairs.
`coupled_Jsq_dot` proves $J^2=J_1^2+J_2^2+2\mathbf J_1\cdot\mathbf J_2$.
`spin_orbit_spectrum` gives the two $\mathbf L\cdot\mathbf S$ values
$\ell/2$ and $-(\ell+1)/2$ for spin half, with only the first allowed at
$\ell=0$. `p_orbital_spectrum` specializes to $1/2$ and $-1$.

## Two spin halves

The [two-spin module](../QM/AngularMomentum/Pair.lean) uses a bijective
coordinate map to the four Bell amplitudes. For exchange $F$ of the two
factors, `TwoHalves.coupled_Jsq_exchange` and
`TwoHalves.coordinates_total_squared` give

$$
J^2=I+F=2P_t,\qquad P_t=(I+F)/2,\qquad P_s=(I-F)/2.
$$

`TwoHalves.singlet_coordinates` identifies the antisymmetric state with
the Bell singlet, including its phase. `TwoHalves.tripletZero_coordinates`
identifies its symmetric partner. `TwoHalves.weight_partition` adds their
two sector weights to the input squared norm. `TwoHalves.spinDot_coordinates`
identifies the Cartesian coupling, with values $-3/4$ and $1/4$ on
the singlet and middle triplet.

`TwoHalves.singlet_invariant` shows that applying a common determinant-one
matrix to both spins preserves the singlet. Measuring the first spin instead
changes the statistics. `TwoHalves.singlet_certain` gives initial singlet
probability one, whereas `TwoHalves.singlet_after_firstUp` gives probability
$1/2$ conditional on obtaining spin up at the first site.

## Sources

The algebraic inputs are the pinned Physlib modules
[Addition](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/PhyslibAlpha/QuantumMechanics/AngularMomentum/Addition.lean),
[NormalizedBasis](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/PhyslibAlpha/QuantumMechanics/AngularMomentum/NormalizedBasis.lean)
and [SpinHalf](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/PhyslibAlpha/QuantumMechanics/AngularMomentum/SpinHalf.lean).

The physical examples follow Quadrivium Press, *Quantum Mechanics*,
[§1.3](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-01-stern-gerlach.md#L340-L386),
[Example 1.3](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-01-stern-gerlach.md#L605-L624),
[§9.2](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L131-L285),
[§§9.4–9.6](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L398-L687)
and [exercises 6–12](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-09-angular-momentum.md#L721-L731).
