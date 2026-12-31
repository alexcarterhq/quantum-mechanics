# Bosons in finitely many modes

Import [`QM.Boson`](../QM/Boson.lean). All the declarations below are in
`QM.Boson`. The mode labels form a finite type $I$. Each occupation vector
$n:I\to\mathbb N$ can have any finite values. The Hilbert space is

$$
\mathcal F_I=\ell^2(\mathbb N^I,\mathbb C),\qquad
\langle x,y\rangle=\sum_n\overline{x_n}y_n .
$$

This is the occupation representation of bosonic Fock space. There is no
upper bound on the particle number. A mode can include internal labels
such as polarization. The construction takes Bose statistics as input.
The equivalence to the Hilbert sum of symmetric coordinate spaces is
proved below. The spin–statistics theorem and infinitely many modes
remain outside this chapter.

## Read the occupation matrix as an operator

[`ket_orthonormal` and `sum_kets`](../QM/Boson/Basis.lean) give the
orthonormality and completeness of the number states. The vacuum is
$|0\rangle$. The submodule `core` is the dense span of finite
superpositions. Its number states `e n` form an algebraic basis.
`occupation_induction` builds every configuration from zero by insertions.

There are two steps from a matrix on this span to a closed operator.

1. [`maximal_domain_iff`](../QM/Boson/Maximal.lean) tests the Hilbert
   adjoint of a core operator $A$ against every number state. A vector
   $x$ belongs to its domain exactly when
   $(\langle A(|n\rangle),x\rangle)_n$ is square summable. Here the first
   slot means the vector $A(|n\rangle)$. The sequence is the output.
2. [`CorePair.closure_eq`](../QM/Boson/Cutoff.lean) proves that when
   two core matrices are formally adjoint and change particle count by
   fixed opposite integers, the closure of each is the adjoint of the
   other. For a matrix taking $k+s$ particles to $k+t$ particles, the
   proof cuts off the input at $N+s$ and the output at $N+t$.
   `CorePair.cutoff_eq` identifies these approximations exactly and
   `CorePair.graph_limit` passes to the limit in both components.

The second step proves that the finite span is a graph core. In particular
the closures below have no extra boundary condition at high occupation.

## Ladder operators and domains

Let $\delta_i$ denote one particle in mode $i$.
[`ann_e` and `cre_e`](../QM/Boson/Ladder.lean) implement

$$
a_i|n\rangle=\sqrt{n_i}\,|n-\delta_i\rangle,\qquad
a_i^\dagger|n\rangle=\sqrt{n_i+1}\,|n+\delta_i\rangle .
$$

At $n_i=0$ the lowering result is zero. `ann` and `cre` are core maps,
while `annihilation` and `creation` act on their full Hilbert domains.
`closure_ann`, `closure_cre`, `annihilation_adjoint` and `creation_adjoint`
identify the closures and both adjoints.

[`annihilation_domain_iff` and `creation_domain_iff`](../QM/Boson/Domain.lean)
characterize both domains by $\sum_n n_i |x_n|^2<\infty$.
The first term below is the occupation mean for a normalized state.

$$
\|a_i x\|^2=\sum_n n_i |x_n|^2,\qquad
\|a_i^\dagger x\|^2=\|a_i x\|^2+\|x\|^2 .
$$

`creation_norm_sq` holds on that whole domain. `ladders_unbounded`
constructs a unit number state exceeding any proposed norm bound for
both ladders. [`ccr`](../QM/Boson/CCR.lean) proves the mixed commutator
on the common invariant core. `ccr_closed`, `annihilation_commutator`
and `creation_commutator` prove

$$
[a_i,a_j^\dagger]=\delta_{ij}I,\qquad
[a_i,a_j]=[a_i^\dagger,a_j^\dagger]=0
$$

on the intersection of the two ordered product domains. The norm identity
requires fewer domain assumptions than this operator equation.

## Particle counting

[`diagonal`](../QM/Boson/Diagonal.lean) realizes any real function of
occupations through [`QM.Wave.EnergyBasis`](../QM/Wave/EnergyBasis.lean).
[`modeNumber_eq`](../QM/Boson/Number.lean) identifies $N_i=a_i^\dagger a_i$
including the domain $\sum_n n_i^2|x_n|^2<\infty$. `number_sum` gives the
total $N=\sum_i N_i$, with eigenvalue $|n|=\sum_i n_i$ on $|n\rangle$.
`number_domain_iff_modes` identifies $D(N)=\bigcap_iD(N_i)$.
`number_zero_iff` makes the vacuum the only zero-particle ray.
`number_eigenvalue_iff` gives exactly the nonnegative integers as point
spectrum when $I$ is nonempty.

## Lifting a one-particle matrix

For an arbitrary complex matrix $A$, [`dGammaCore`](../QM/Boson/OneBody.lean)
acts by $\sum_{ij}A_{ij}a_i^\dagger a_j$ on finite superpositions.
`dGamma_closure` and `dGamma_adjoint` construct the closed operator
$d\Gamma(A)$ and prove $d\Gamma(A)^*=d\Gamma(A^*)$. In particular
`dGamma_selfAdjoint` applies to every Hermitian $A$. A diagonal matrix
gives the energy $\sum_i A_{ii}n_i$ and `dGamma_identity` gives $N$.

[`dGamma_action` and `dGamma_norm_le`](../QM/Boson/Action.lean) show
that the finite sum is defined for all $x\in D(N)$ and obeys

$$
\|d\Gamma(A)x\|\le \left(\sum_{ij}|A_{ij}|\right)\|Nx\| .
$$

The maximal domain can be larger. For example $A=0$ imposes no condition.
[`oneParticle_inner` and `dGamma_oneParticle`](../QM/Boson/Orbital.lean)
show that $u\mapsto a^\dagger(u)|0\rangle$ preserves inner products and
takes $Au$ to $d\Gamma(A)a^\dagger(u)|0\rangle$. The lift preserves
commutators on the core. On natural product domains
[`dGamma_commutator_le`](../QM/Boson/Algebra.lean) proves operator
inclusion in $d\Gamma(AB-BA)$.

## Dynamics

For Hermitian $A$, time evolution is the spectral unitary group
$U(t)=\exp(-it\,d\Gamma(A)/\hbar)$ with $\hbar>0$. The construction
adds no zero-point energy. [`Homogeneous.event_graph`](../QM/Boson/Conservation.lean)
checks that every number-event projector preserves the Hamiltonian
domain and intertwines its action. Uniqueness for the Schrödinger equation
then gives `dGamma_number_event` for every initial vector.
`dGamma_sector_probability` conserves the Born probability of each
particle count. `number_law_conserved` conserves the entire distribution
for every normalized state, including states outside the generator domain.

For a list $u_1,\ldots,u_k$ of orbitals,
[`evolve_prepare`](../QM/Boson/Propagation.lean) proves

$$
U(t)a^\dagger(u_1)\cdots a^\dagger(u_k)|0\rangle =
a^\dagger(V(t)u_1)\cdots a^\dagger(V(t)u_k)|0\rangle,\quad
V(t)=\exp(-it A/\hbar).
$$

Repeated orbitals are allowed. The creation product need not have norm
one. The proof differentiates finite preparations under every linear
map from the core to the Hilbert space. The product rule then uses only
derivatives of the scalar components and finitely many vector paths.
Strong solution uniqueness identifies this path with the unitary evolution.

## Coherent fields and number sectors

[`productState`](../QM/Boson/Product.lean) constructs a Hilbert vector
from any finite family of square-summable sequences. In particular,
[`coherent`](../QM/Boson/Coherent.lean) has coefficients

$$
\langle n|\alpha\rangle =
 e^{-J/2}\prod_i\frac{\alpha_i^{n_i}}{\sqrt{n_i!}},\qquad
 J=\sum_i|\alpha_i|^2 .
$$

`norm_coherent` proves normalization and `coherent_mem_number` places
this vector in $D(N)$. The joint counts are independent Poisson variables.
`coherent_mean` and `coherent_variance` both give $|\alpha_i|^2$.
`coherent_overlap_sq` gives
$|\langle\alpha|\beta\rangle|^2=\exp(-\sum_i|\alpha_i-\beta_i|^2)$.
`coherent_dGamma` evaluates the expectation as $\alpha^* A\alpha$.
[`joint_eigenstate_iff`](../QM/Boson/CoherentFlow.lean) characterizes
all unit solutions of $a_i x=\alpha_i x$ for every $i$ as phase multiples
of this vector, including the annihilator domains.

Let $P_k$ be the spectral projection of $N$ for exactly $k$ particles.
[`number_probability` and `coherent_total_poisson`](../QM/Boson/Counting.lean)
sum the weights of every configuration with that total. The result and
[`coherent_sector`](../QM/Boson/Condensate.lean) give

$$
\|P_k|\alpha\rangle\|^2=e^{-J}J^k/k!,\qquad
P_k|\alpha\rangle = \frac{e^{-J/2}}{k!}
                   a^\dagger(\alpha)^k|0\rangle .
$$

`norm_power_sq` gives $k!J^k$ for the squared norm of the creation
product. [`evolve_coherent`](../QM/Boson/CoherentFlow.lean) compares
each sector using `evolve_prepare` and conservation, then concludes
$U(t)|\alpha\rangle=|V(t)\alpha\rangle$ with the phase fixed by the
positive vacuum amplitude. These identities cover a zero input field.

## Optical interference

In the subnamespace `BeamSplitter`, the [coupling](../QM/Boson/BeamSplitter.lean)
with real frequency $g$ has the exact one-body evolution

$$
A=\hbar g\begin{pmatrix}0&i\\-i&0\end{pmatrix},\qquad
V(t)=\begin{pmatrix}\cos\theta&\sin\theta\\
                    -\sin\theta&\cos\theta\end{pmatrix},\qquad \theta=gt.
$$

For one identical boson in each port,
[`pair_output`](../QM/Boson/Interference.lean) yields

$$
U(t)|1,1\rangle =
\frac{\sin(2\theta)}{\sqrt{2}}(|2,0\rangle-|0,2\rangle)
+\cos(2\theta)|1,1\rangle .
$$

`hong_ou_mandel` gives zero coincidence amplitude at $\theta=\pi/4$
and probability $1/2$ for each bunched outcome.
[`left_single_probability`](../QM/Boson/Ports.lean) computes
$\cos^2(2\theta)$ directly from the spectral projector for count one
at the first port. In the same file `equal_inputs` sends coherent
labels $(z,z)$ to $(\sqrt{2}z,0)$ at that angle. `bright_dark` gives
probability one for a zero count in port two and a Poisson law of mean
$2|z|^2$ in port one. `opposite_inputs` gives $(0,-\sqrt{2}z)$
from $(z,-z)$.

## Unitary second quantization

For a one-body matrix $V$, [`gammaCore`](../QM/Boson/Lift.lean)
acts on finite creation products by replacing every orbital $u$ with
$Vu$. This multiplicative lift respects matrix products.
[`gammaCore_adjoint`](../QM/Boson/Adjoint.lean) identifies the adjoint
pairing with the conjugate transpose on that core. If $V^*V=I$,
[`gamma`](../QM/Boson/Gamma.lean) extends it to an isometry on the
whole Hilbert space. The construction works between different finite
mode sets. Under the additional equation $VV^*=I$, `gammaUnitary` is
a surjective isometry with inverse $\Gamma(V^*)$.
`gamma_unique` proves uniqueness among continuous linear lifts.

[`gamma_creation_iff`, `gamma_annihilation_iff` and `gamma_dGamma_iff`](../QM/Boson/Covariance.lean)
give equalities of closed graphs under a unitary change of basis.
For example $\Gamma(V)$ maps the graph of $d\Gamma(H)$ onto that of
$d\Gamma(K)$ when $VH=KV$. The proof passes both coordinates through
the limit of finite cutoffs. For Hermitian $H$,
[`evolve_eq_gamma`](../QM/Boson/Representation.lean) proves the
continuous operator identity

$$
\exp(-it\,d\Gamma(H)/\hbar)=\Gamma(\exp(-it H/\hbar)).
$$

## What a passive network measures

An input list $c$ and output list $r$ each have $k$ entries. Each
occurrence specifies one creation operator, including repeated entries.
Write $n$ and $m$ for the respective occupation vectors.
[`prepare_perm` and `prepare_ports`](../QM/Boson/Labels.lean) show that
the order has no effect and give the precise normalization

$$
\prod_{j=1}^{k}a^\dagger_{c_j}|0\rangle
=\sqrt{D(n)}\,|n\rangle,\qquad D(n)=\prod_i n_i!.
$$

Thus the ordered product has squared norm $D(n)$, whereas the occupation
ket has norm one. For arbitrary orbitals,
[`packet_inner`](../QM/Boson/Permanent.lean) proves that two such
products have inner product $\operatorname{per}(\langle u_i,v_j\rangle)$.
The expansion uses the CCR to contract a creator with each possible
partner, once per location.

The matrix $V$ acts on columns. Input repetitions select columns and
output repetitions select rows of $V[r,c]$. In
[`packet_transition`](../QM/Boson/Transition.lean) the matrix element
between the two ordered products equals the bare permanent.
`permanent_amplitude` and `permanent_probability` yield

$$
\langle m|\Gamma(V)|n\rangle
  =\frac{\operatorname{per}(V[r,c])}{\sqrt{D(m)}\sqrt{D(n)}},\qquad
p(m\mid n)=\frac{|\operatorname{per}(V[r,c])|^2}{D(m)D(n)} .
$$

`exists_occupancy` covers any chosen $k$-particle occupation, including
the vacuum. [`gamma_selection`](../QM/Boson/Selection.lean) gives
zero amplitude for different total counts. `permanent_normalized` proves
that the probabilities sum to one over distinct output occupations.
`gamma_event` intertwines every total-count event and `gamma_coherent`
shows that an isometric network carries $|\alpha\rangle$ to
$|V\alpha\rangle$. [`evolve_permanent_probability`](../QM/Boson/Representation.lean)
specializes the count law to the spectral propagator.

## First quantization and the full direct sum

Fix $k\ge 0$. An ordered coordinate $p\in I^k$ specifies a mode label
for each particle slot. Its occupation vector $n(p)$ counts occurrences
of each label. [`occupancy_permutation`](../QM/Boson/Sector.lean)
proves that two tuples have the same occupation exactly when a permutation
of slots relates them. We use the symmetric subspace defined by
[`QM.Identical.Bosonic`](../QM/Identical.lean), with the ordinary sum
of squared moduli over **ordered** tuples.

[`firstQuantization`](../QM/Boson/FirstQuantization.lean) is a surjective
complex linear isometry from the range of the spectral projector $P_k$
onto that subspace. For $x$ in this sector its coordinate formula is

$$
(\mathcal U_k x)(p)=\sqrt{\frac{D(n(p))}{k!}}\,x(n(p)).
$$

The inverse `pack` samples one representative of each occupation and
divides by that factor. Symmetry makes the choice harmless.
[`coordinates_packet`](../QM/Boson/Sector.lean) takes a creation
product to [the symmetrized product](../QM/Boson/Symmetric.lean)
$\sum_{\sigma\in S_k}\prod_j u_{\sigma(j)}(p_j)/\sqrt{k!}$.
For repeated orbitals the full sum retains repeated terms.

[`word_count` and `ordered_grouped`](../QM/Boson/Statistics.lean)
give exactly $k!/D(n)$ distinct tuples at occupation $n$. Their combined
Born weight equals $|x(n)|^2$. `ordered_port` also identifies the sum
over tuples with $n_i=\ell$ with the spectral weight for $N_i=\ell$.
Thus a detector which ignores slot order counts each occupation once.

The [`tensorPower`](../QM/Boson/TensorPower.lean) matrix element from
$q$ to $p$ is $\prod_j V_{p_j q_j}$. The
[`tensorSum`](../QM/Boson/TensorSum.lean) instead acts by

$$
(H^{[k]}\psi)(p)=\sum_{j=1}^k\sum_{a\in I}H_{p_j a}\,
\psi(p_1,\dots,p_{j-1},a,p_{j+1},\dots,p_k).
$$

[`fockEquivalence`](../QM/Boson/DirectSum.lean) combines the individual
maps as a unitary onto the Hilbert direct sum
$\bigoplus_{k\ge 0}\ell^2_{\rm sym}(I^k)$. Write $\psi_k=\mathcal U_kP_k x$.
[`coordinates_parseval`](../QM/Boson/Blocks.lean) gives
$\sum_k\|\psi_k\|^2=\|x\|^2$ and `coordinates_born` identifies each term
with the particle-count weight. For arbitrary vectors `fock_gamma`
acts by $V^{\otimes k}$ on component $k$, and `fock_evolve` does so for
$V=e^{-itH/\hbar}$ when $H$ is Hermitian.

[`dGamma_graph_coordinates`](../QM/Boson/Hamiltonian.lean) identifies
the entire closed graph by the component equations. In particular
`fock_dGamma_domain` and `fock_dGamma` give

$$
x\in D(d\Gamma(H))\ \Longleftrightarrow\
\sum_k\|H^{[k]}\psi_k\|^2<\infty,\qquad
(\mathcal U\,d\Gamma(H)x)_k=H^{[k]}\psi_k .
$$

The generator requires this summability. Its unitary evolution acts
on all vectors in the Hilbert space.

## Source passages

P. Costa Rico, P. Gondolf and T. Möbus,
[Instantaneous Sobolev Regularization for Dissipative Bosonic Dynamics](https://arxiv.org/abs/2512.04066v2),
[preliminaries, lines 181–192 of the indexed TeX](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68b683bbc4583979a/editable-corpus/sources/190307/source0.tex#L181-L192),
give the occupation basis, ladder normalization, CCR, number operators,
finite Fock span and coherent amplitudes. [Line 124](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68b683bbc4583979a/editable-corpus/sources/190307/source0.tex#L124)
contains the hopping term. These passages fix conventions. The domain,
closure, matrix-bound and conservation arguments above are Lean derivations.
This chapter treats closed-system dynamics and makes no claim about the
paper's dissipative regularization theorem.

U. Leonhardt,
[Quantum Physics of Simple Optical Instruments](https://arxiv.org/abs/quant-ph/0305007),
[indexed TeX lines 1959–2023](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-0305007/text.tex#L1959-L2023),
uses this real balanced matrix in lines 1964–1971. Lines 1973–1983
compare coherent inputs of equal or opposite phase. Lines 1985–1993
give the signed two-photon output and lines 1995–2023 discuss bunching.
The angle-dependent probabilities and spectral evolution above follow
from the chosen time-independent coupling.

S. Chin and J. Huh,
[Generalized concurrence in boson sampling](https://doi.org/10.1038/s41598-018-24302-5),
[journal PDF, p. 5, Eqs. (17)–(18)](https://raw.githubusercontent.com/manjunath5496/999-Quantum-Physics-Articles/6be8c6edf58c397d8c643710796bf0df2394f1f7/s41598-018-24302-5.pdf#page=5),
give the creator transformation and the permanent divided by
$\prod_i\sqrt{n_i!m_i!}$. Their Eq. (17) puts the input index first.
Here $V_{ji}$ is the coefficient for input $i$ and output $j$, so $V$
is the transpose of that matrix. Transposition preserves the permanent.
The row and column choices above follow directly from the creator action.

S. Novák and R. García-Patrón,
[Laplace expansions and tree decompositions](https://arxiv.org/abs/2412.18664),
[indexed HTML, §II.1, Eqs. (2)–(6b)](https://github.com/DarshilRamesbhaiVaghasiya008/NLP-Knowledge-Graph/blob/db0ac5ee6e521c1f4ef9c3c2109d24bcef095525/papers/2412.18664.html),
normalize the full permutation sum by $1/\sqrt{k!D(n)}$ in Eq. (2).
Each distinct tuple occurs $D(n)$ times, giving the coordinate factor
above. Eqs. (3)–(6b) relate the tensor action, Born probability and
permanent, with input index first in Eq. (3). The proofs of the onto
isometry and the full generator domain are separate Lean derivations.
