# Finite-mode fermionic Fock space

Each mode can hold at most one fermion. With $m$ modes, the space has
dimension $2^m$. A mode label may include spin.

Import [`QM.Fermion`](../QM/Fermion.lean) and open its namespace. The mode
type `ι` must be finite and linearly ordered. The model assumes fermionic
occupancy and the parity sign convention below. It imposes no parity
superselection rule. The model covers finitely many modes and does
not derive the spin-statistics theorem.

## How mode order fixes the sign

A configuration $S$ is a finite subset of the $m$ modes.
[`Space`](../QM/Fermion/Basis.lean) is the complex Hilbert space of all
amplitudes on these configurations. `dimension` gives $2^m$ and
`ket_orthonormal` proves orthonormality of the coordinate kets. The vacuum
is the ket of the empty set. Define

$$
s_i(S)=(-1)^{|\{j\in S:j<i\}|}.
$$

[`ladderMatrix`](../QM/Fermion/Ladder.lean) implements the following
actions as continuous complex linear maps.

$$
a_i^\dagger|S\rangle =
\begin{cases} s_i(S)|S\cup\{i\}\rangle&i\notin S,\\0&i\in S,\end{cases}
\qquad
a_i|S\rangle =
\begin{cases} s_i(S)|S\setminus\{i\}\rangle&i\in S,\\0&i\notin S.\end{cases}
$$

`prepare_basis` produces every configuration by an increasing written
product of creators, with the rightmost factor acting first.
`star_create` and `star_annihilate` prove mutual adjointness.
For different modes `exchange_sign` supplies the relative minus sign.
The [canonical anticommutation relations](../QM/Fermion/CAR.lean)
then follow as operator equalities in `car_mixed`, `car_create` and
`car_annihilate`.

$$
\{a_i,a_j^\dagger\}=\delta_{ij}I,\qquad
\{a_i^\dagger,a_j^\dagger\}=\{a_i,a_j\}=0.
$$

`exclusion` proves that applying a creator twice gives zero.
[`vacuum_iff`](../QM/Fermion/Measurement.lean) identifies the common
kernel of all annihilators with the vacuum line.

## What a number measurement predicts

Each $n_i=a_i^\dagger a_i$ is a projection, and all of these projections
commute. For a unit state $\psi$, `occupation_weight`, `annihilation_weight`
and `creation_weight` give

$$
\Pr(n_i=1)=\sum_{S\ni i}|\psi(S)|^2=\|a_i\psi\|^2,
\qquad \Pr(n_i=0)=\|a_i^\dagger\psi\|^2.
$$

`occupation_repeat` gives probability one after conditioning on an occupied
outcome of positive probability. `occupation_certain` characterizes
certainty by $a_i^\dagger\psi=0$.

| Question | Lean result |
| --- | --- |
| What operator counts particles? | [`number_eq_sum`, `number_ket`, `number_mean`](../QM/Fermion/Number.lean) give $N=\sum_i n_i$, the configuration eigenvalue and the mean. |
| What are its possible readings? | `number_eigenvalue_iff` gives exactly $0,\ldots,m$. `numberMeasurement`, `number_spectral` and `sector_probabilities` give the projections, spectral sum and normalized distribution. |
| How large is each sector? | [`sector_eigenspace`, `sector_dimension`](../QM/Fermion/Sector.lean) give $N\psi=k\psi$ there and dimension $\binom{m}{k}$. |
| What is conserved if $[N,H]=0$? | `sector_probability_conserved` proves conservation of every sector probability for each self-adjoint $H$ commuting with $N$. |

## Orbitals, determinants and normalization

[`creator`](../QM/Fermion/Orbital.lean) sends $u$ to
$a^\dagger(u)=\sum_i u_i a_i^\dagger$. Its adjoint is conjugate-linear in
$u$. `orbital_car` gives $\{a(u),a^\dagger(v)\}=\langle u,v\rangle I$.
[`slater`](../QM/Fermion/Slater.lean) creates $n$ orbitals from the
vacuum in their given written order. `slater_contraction` moves an
annihilator through the product with alternating signs, and
`slater_overlap` deduces

$$
\langle S(u),S(v)\rangle=\det(\langle u_i,v_j\rangle)_{i,j=1}^n.
$$

`slater_normalized` applies to orthonormal orbitals. `slater_repeated`
and [`slater_overfilled`](../QM/Fermion/Configuration.lean) handle repeated
orbitals and $n>m$. `sector_slater_span` proves that linear combinations
of Slater products fill the entire $n$-particle sector.

For strictly increasing occupied modes $p_1<\cdots<p_n$,
`slater_amplitude` gives the amplitude $\det(u_j(p_i))$.
`slater_first_quantized_amplitude` identifies the corresponding
[particle-labelled wavefunction](../QM/Identical.lean) with that
determinant divided by $\sqrt{n!}$. Each occupation configuration occurs
once in Fock coordinates and $n!$ times under distinct labellings.
`slater_first_quantized` verifies equality of the two inner products.

## Dynamics and a tunneling prediction

For any one-body matrix $A$, [`dGamma`](../QM/Fermion/OneBody.lean)
defines $d\Gamma(A)=\sum_{ij}A_{ij}a_i^\dagger a_j$.
`dGamma_adjoint` and `dGamma_commutator` prove that this lift preserves
adjoints and commutators. `dGamma_identity` gives $d\Gamma(I)=N$.
`dGamma_singleton` recovers every entry $A_{ij}$ from the one-particle
sector. `dGamma_sector_conserved` applies the number conservation result.

With time-independent Hermitian $A$, let $U(t)=\exp(-itA/\hbar)$, for
$\hbar>0$ and real time $t$. [`evolve_slater`](../QM/Fermion/Propagation.lean)
evolves each occupied orbital by $U(t)$. The proof differentiates the
creation formula and invokes uniqueness of the Schrödinger solution in
[`QM.Dynamics`](../QM/Dynamics.lean). For increasing initial and final
configurations $p,q$ of equal length, `transition_amplitude` gives

$$
\langle q|\exp(-it\,d\Gamma(A)/\hbar)|p\rangle
=\det(U(t)_{q_i,p_j}).
$$

The algebraic propagation identity holds even for general complex $A$.
`transition_normalized` uses self-adjointness to prove that the squared
amplitudes over all final configurations sum to one.

For a single edge between distinct sites $i,j$ take
$H=\hbar g X$ with $X=a_i^\dagger a_j+a_j^\dagger a_i$, where $g$ is a
real angular frequency. [`hopping_square`](../QM/Fermion/Hopping.lean)
identifies $X^2$ with the projection onto unequal endpoint occupations.
[`hopping_evolution`](../QM/Fermion/Flow.lean) computes the exact
propagator from $X^3=X$. Empty or doubly occupied endpoints are
stationary. For arbitrary spectator occupations $S$ disjoint from
$\{i,j\}$, `evolve_single` yields

$$
e^{-itH/\hbar}|S\cup\{i\}\rangle
=\cos(gt)|S\cup\{i\}\rangle
-i\,s_i(S)s_j(S)\sin(gt)|S\cup\{j\}\rangle .
$$

The sign affects the complex amplitude. `arrival_probability` and
`departure_probability` give the occupation probabilities
$\sin^2(gt)$ at $j$ and $\cos^2(gt)$ at $i$.

## Majorana normalization and a source check

[`majorana`](../QM/Fermion/Majorana.lean) uses
$\gamma_{i,0}=a_i^\dagger+a_i$ and
$\gamma_{i,1}=i(a_i^\dagger-a_i)$. `majorana_car` proves
$\{\gamma_\alpha,\gamma_\beta\}=2\delta_{\alpha\beta}I$.
`majorana_selfAdjoint`, `majorana_unitary` and `majorana_parity` give
Hermitian unitaries with $-i\gamma_{i,0}\gamma_{i,1}=I-2n_i$.

The [indexed v1 HTML of Khatri, Zohren and Matos, equations
(88)–(94)](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2506.22310.html#L1769-L1825)
uses the opposite sign for the second Majorana in (92). That convention
leaves its square unchanged. The MathML alternative text and TeX
annotations of [equation (93)](https://arxiv.org/html/2506.22310v1#Pt0.A3.E93)
give $\{c_j,c_k\}=2\delta_{jk}I$, while
[equation (94)](https://arxiv.org/html/2506.22310v1#Pt0.A3.E94)
shows $c_j^2=2I$. These statements in the indexed rendering are
inconsistent. Putting $k=j$ gives

$$
2c_j^2=c_j c_j+c_j c_j=\{c_j,c_j\}=2I
\quad\Longrightarrow\quad c_j^2=I.
$$

`square_of_self_anticommutator` verifies that implication for every
bounded operator on a complex inner product space. `majorana_square`
and `majorana_not_double` specialize it and exclude the doubled square
in this representation. This observation concerns the pinned HTML
rendering alone. Other editions and the PDF are outside this comparison.

## Reading links

- [*Quantum Mechanics, A Spins-First, Experimental Approach*, sections 11.4–11.5](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-11-identical-particles.md#L362-L438)
  gives the particle-labelled normalization, exclusion and occupation
  operators.
- [Guaita, section 2](https://arxiv.org/html/2401.10077v3#S2.p1.18)
  introduces the vacuum construction, dimension, Majoranas and parity.
- [*Physically-Motivated Guiding States for Local Hamiltonians*, appendix E](https://arxiv.org/html/2509.25815v2#A5.SS1.SSS4.6.p2.12)
  discusses occupation amplitudes for number-conserving Gaussian states.
  The determinant case above uses explicit orbitals.
- [Cruz, Wild, Bañuls and Cirac, equation (10)](https://arxiv.org/html/2505.05411v1#S0.E10)
  gives a hopping chain with an on-site term. The single-edge example
  isolates one hopping term with $\hbar g=-J$ and omits the on-site term.
