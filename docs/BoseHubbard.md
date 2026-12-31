# Bose–Hubbard dynamics without a particle cutoff

Each site in a finite set $I$ can hold any number of bosons. A site with
$n_i$ particles has $n_i(n_i-1)/2$ unordered pairs. Each pair contributes
the real energy $U_i$.

Import [`QM.BoseHubbard`](../QM/BoseHubbard.lean) and open its namespace.
The Hamiltonian acts on the [bosonic Hilbert space](Boson.md)
$\ell^2(\mathbb N^I)$. The Hermitian matrix $A$ gives the one-body energies
and hopping amplitudes. We use $\hbar>0$ and the evolution $e^{-iHt/\hbar}$.

$$
H=\sum_{i,j} A_{ij} a_i^\dagger a_j+
   \frac12\sum_i U_i n_i(n_i-1).
$$

For real hopping $-J$ on an undirected graph, one edge contributes
$-J(a_i^\dagger a_j+a_j^\dagger a_i)$. The diagonal of $A$ gives
the site energies.

## The operator and its domain

[`interaction_quartic`](../QM/BoseHubbard/Model.lean) derives the
interaction on the dense finite span from $(a_i^\dagger)^2a_i^2$.
`closure_matrix` identifies the closure of the full core matrix with
`hamiltonian A U`. `adjoint` replaces $A$ by $A^\dagger$, so
`selfAdjoint` applies to every Hermitian $A$. The free and purely
diagonal cases are `free` and `atomic`. For arbitrary couplings
`domain_iff` tests square summability of the combined output row.
`sum_graph` recovers the operator sum on the intersection of the two
individual domains.

Let $N$ count all particles. [`numberSquared_eq` and
`numberSquared_domain`](../QM/BoseHubbard/Domain.lean) give

$$
D(N^2)=\left\{x:\sum_n\left(\sum_i n_i\right)^4 |x_n|^2<\infty\right\}
\subseteq D(H).
$$

The inclusion is `numberSquared_le`. If $U_i\ge u>0$ for every site,
[`repulsive_domain`](../QM/BoseHubbard/Repulsion.lean) proves equality.
`attractive_domain` does the same for $U_i\le u<0$. For uniform
$U\ne0$, `uniform_sum` identifies the closed operator with the sum on
its natural domain. The domain statements require no particle cutoff.
For mixed signs or vanishing couplings, the general row and block tests
still apply.

The key estimates are [`hopping_bound` and `block_lower`](../QM/BoseHubbard/Estimates.lean).
On $k$ particles the hopping norm is bounded by $kS$ with
$S=\sum_{ij}|A_{ij}|$. At $M$ sites with $U_i\ge u>0$, counting
same-site pairs and using Cauchy–Schwarz gives

$$
\big[u k^2-(uM+2MS)k\big]\|\psi\|
\le 2M\|H_k\psi\|.
$$

`fourth_bound` uses this inequality to control the fourth moment by
the graph norm. Reversing the sign of the whole Hamiltonian handles
attraction. This norm estimate alone gives no ground state for an
attractive system with unlimited occupation.

## Reduction to symmetric wavefunctions

Write $\psi_k$ for the $k$-particle component of $x$ in the [Hilbert
sum of symmetric spaces](../QM/Boson/DirectSum.lean). For an ordered
configuration $p=(p_1,\ldots,p_k)$, let $n_i(p)$ count the entries
equal to $i$. [`block_apply`](../QM/BoseHubbard/Blocks.lean) proves

$$
(H_k\psi)(p)=\sum_{r=1}^k\sum_j A_{p_r j}\,
\psi(p_1,\ldots,p_{r-1},j,p_{r+1},\ldots,p_k)
+\left(\sum_i \frac{U_i}{2}n_i(p)(n_i(p)-1)\right)\psi(p).
$$

`graph_blocks` and `domain_blocks` characterize the full operator by
these equations on every component, with
$\sum_k\|H_k\psi_k\|^2<\infty$. [`finiteHamiltonian_symmetric` and
`component_evolution`](../QM/BoseHubbard/Dynamics.lean) show that
each symmetric block is Hermitian and

$$
(e^{-iHt/\hbar}x)_k=e^{-iH_kt/\hbar}\psi_k .
$$

The propagator identity holds for **all** Hilbert vectors. The proof
solves the finite-dimensional equation on the operator domain and
extends by continuity. `number_projection` and `sector_probability`
give conservation of total-number projections and their Born weights.

[`Spectrum.system`](../QM/BoseHubbard/Eigenbasis.lean) assembles an
orthonormal Hilbert basis by diagonalizing each symmetric block. Each
mode is indexed by particle count and a slot within that finite block,
retaining all multiplicities. `Spectrum.mode_graph` verifies its
eigenvalue equation in the graph of the full Hamiltonian, and
`Spectrum.complete` rules out an orthogonal remainder. This argument
allows repeated energies and accumulation points across particle counts.

## Two particles on two sites

In `QM.BoseHubbard.Dimer` use the basis

$$
|S\rangle=|1,1\rangle,\qquad
|\pm\rangle=(|2,0\rangle\pm|0,2\rangle)/\sqrt2 .
$$

[`sector_state`](../QM/BoseHubbard/Dimer.lean) proves that every
state of total number two has these coordinates. For $A_{12}=A_{21}=-J$,
zero diagonal and $U_i=U$, [`energy_state`](../QM/BoseHubbard/DimerAction.lean)
and [`two_energy_iff`](../QM/BoseHubbard/DimerSpectrum.lean) give the
matrix and the exhaustive set of eigenvalues in this sector,

$$
H_2=\begin{pmatrix}0&-2J&0\\-2J&U&0\\0&0&U\end{pmatrix},
\qquad E\in\left\{U,\frac{U+g}{2},\frac{U-g}{2}\right\},
\qquad g=\sqrt{U^2+16J^2}.
$$

[`flow_spectral`](../QM/BoseHubbard/DimerEigen.lean) decomposes the
input among the three branches. [`flow_state`](../QM/BoseHubbard/DimerFlow.lean)
combines their phases into the exact propagator. For
$\theta=gt/(2\hbar)$ and $\delta=Ut/(2\hbar)$, the even block after
removing $e^{-i\delta}$ has diagonal entries
$\cos\theta\pm i(U/g)\sin\theta$ and both off-diagonal entries
$i(4J/g)\sin\theta$. The odd coefficient then has phase $e^{-i\delta}$.
At $J=U=0$ the evolution is the identity (`flow_zero`). The Lean
formulas use total division, with $0/0=0$ at that point.

[`separated_statistics` and `left_statistics`](../QM/BoseHubbard/DimerMeasurements.lean)
compute the weights of the **spectral projections** of the left-site
number operator. Let $P_k$ be the probability of counting $k$ particles
on the left. Put

$$
p=\frac{16J^2}{U^2+16J^2}\sin^2\theta,\qquad
d=\cos\theta-i(U/g)\sin\theta,\qquad q=e^{-i\delta}.
$$

| Input | $P_0$ | $P_1$ | $P_2$ |
| --- | --- | --- | --- |
| $\lvert1,1\rangle$ | $p/2$ | $1-p$ | $p/2$ |
| $\lvert2,0\rangle$ | $\lvert d-q\rvert^2/4$ | $p/2$ | $\lvert d+q\rvert^2/4$ |

For separated particles the maximum total probability of sharing a
site is $16J^2/(U^2+16J^2)$, attained at $t=\pi\hbar/g$ for $g>0$
(`pairChance_upper` and `pairChance_peak`). `pairChance_bound` gives
the uniform estimate $p\le16J^2/U^2$ for $U\ne0$.

### An interacting transfer experiment

Set $J=\sqrt3\,\varepsilon$, $U=4\varepsilon$ with $\varepsilon>0$,
and $\tau=\pi\hbar/(4\varepsilon)$. The gap is $8\varepsilon$.
[`quarter_period`](../QM/BoseHubbard/DimerTransfer.lean) acts as
$(x,y,z)\mapsto(ix,iy,-z)$ on the three basis coefficients. Hence

* At $\tau$, `pair_superposition` sends $|2,0\rangle$ to
  $\tfrac{i-1}{2}|2,0\rangle+\tfrac{i+1}{2}|0,2\rangle$.
  `pair_superposition_statistics` gives equal double-count probabilities
  and zero coincidences. The state equality retains the relative phase.
* At $2\tau$, `pair_transfer` gives exactly $-|0,2\rangle$.
* At $4\tau$, `revival` returns every two-particle input to itself.

## Atomic filling plateaux and their boundaries

Turn hopping off and choose $A=-\mu I$. The chemical potential $\mu$
and uniform repulsion $u>0$ have units of energy. In `Atomic`,
[`hamiltonian_eq`](../QM/BoseHubbard/Atomic.lean) identifies the full
grand Hamiltonian, including its domain, with the diagonal of

$$
E(m)=\sum_i e(m_i),\qquad
e(k)=\tfrac u2 k(k-1)-\mu k.
$$

[`difference` and `site_min_iff`](../QM/BoseHubbard/AtomicSite.lean)
use $e(k+1)-e(k)=uk-\mu$ to minimize this sequence. At $M\ge1$
sites, `plateau_iff` proves that the configuration with $n$ particles
at **each** site minimizes the grand energy over the operator domain
exactly in the following intervals.

| Occupation | Chemical potential |
| --- | --- |
| $n=0$ | $\mu\le0$ |
| $n\ge1$ | $u(n-1)\le\mu\le un$ |

[`ground` and `first_excitation`](../QM/BoseHubbard/AtomicSpectrum.lean)
give the bottom $E_0=M e(n)$ of the full spectrum and, strictly
inside the interval, the next energy $E_0+\Delta$. Here

$$
\Delta=
\begin{cases}
-\mu & n=0,\\
\min\{un-\mu,\ \mu-u(n-1)\} & n>0.
\end{cases}
$$

A single-site defect attains the gap (`gap_attained`).
[`gap_bound`](../QM/BoseHubbard/AtomicGround.lean) controls the weight
outside the uniformly filled configuration $m_\ast$. For a normalized
domain vector $x$,

$$
\Delta(1-|x_{m_\ast}|^2)\le\operatorname{Re}\langle x,Hx\rangle-E_0 .
$$

`minimum_iff` identifies equality at the minimum with membership in
the ground eigenspace. `unique_ground` gives uniqueness up to phase
in the interior. At $\mu=un$,
[`boundary_eigenspace` and `boundary_rank`](../QM/BoseHubbard/AtomicMultiplicity.lean)
prove that the full eigenspace is the span of the configurations with
$m_i\in\{n,n+1\}$ independently at each site. Its complex dimension
is $2^M$. This count includes all particle sectors of the grand
Hamiltonian.

## Source passages and scope

M. Łącki, B. Damski and J. Zakrzewski,
[Locating the quantum critical point of the Bose-Hubbard model through singularities of simple observables](https://doi.org/10.1038/srep38340),
[journal PDF p. 1, Eq. (1)](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/srep38340.pdf#page=1),
indexed as `journal/srep38340` and linked to
[arXiv:1605.04316](https://arxiv.org/abs/1605.04316), gives the
nearest-neighbour Hamiltonian, number operators and commutators.
The operator-domain results and interacting dimer predictions above
are Lean derivations from this model. The paper's thermodynamic-limit
critical point lies outside these finite-site results. Conventions for
the bosonic ladder operators are documented in [Bosons](Boson.md).

S. S. Jahromi and R. Orús,
[Thermal bosons in 3d optical lattices via tensor networks](https://doi.org/10.1038/s41598-020-75548-x),
[journal PDF p. 3, Eq. (5)](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-020-75548-x.pdf#page=3),
indexed as `journal/s41598-020-75548-x` and linked to
[arXiv:2005.00314](https://arxiv.org/abs/2005.00314), includes the
chemical potential with the sign used here. The arbitrary-integer
intervals, gap and multiplicities above follow by setting their hopping
coefficient to zero and keeping the full occupation space.
