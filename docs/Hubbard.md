# The spinful Fermi–Hubbard model

Each site can be empty, hold one fermion of either spin or hold two
fermions of opposite spin. The [fermionic Fock space](Fermion.md) for
$L$ sites has [`dimension`](../QM/Hubbard/Local.lean) $4^L$. A state can
superpose configurations with different particle numbers.

Import [`QM.Hubbard`](../QM/Hubbard.lean) and open its namespace. Sites
form a finite ordered type $I$. Order the modes by site, then by spin with
$↑$ before $↓$. Each subset gives one basis ket. This order fixes the
signs when using the canonical anticommutation relations, or CAR.

## The Hamiltonian

A bond list `G` is a finite set of ordered site pairs. To represent an
undirected simple graph, include each edge once, in either orientation.
The operator `bond` includes hopping in both directions. The theorem
`bond_comm` shows that reversing an edge leaves the operator unchanged.
Listing both orientations counts the bond twice. With real hopping $t_{pq}$ and on-site energy $U$,

$$
H=-\sum_{(p,q)\in G} t_{pq}\sum_{\sigma=\uparrow,\downarrow}
(c^\dagger_{p\sigma}c_{q\sigma}+c^\dagger_{q\sigma}c_{p\sigma})
+U\sum_p D_p,\qquad D_p=n_{p\uparrow}n_{p\downarrow}.
$$

[`hamiltonian` and `grand`](../QM/Hubbard/Model.lean) implement $H$
and $K=H-\mu N$ with $N$ the total particle count. All couplings and
$\mu$ have energy units. Evolution uses $e^{-iHs/\hbar}$ at time $s$
with $\hbar>0$. `selfAdjoint` and `grand_selfAdjoint` prove Hermiticity.
`number_conserved` and `number_grand` establish the respective
commutators. `sector_probability` and `grand_sector_probability`
show that every total-count Born weight stays constant.

[`doublon_projection` and `doublon_weight`](../QM/Hubbard/Local.lean)
identify the event of a doubly occupied site. `onsite_mean` gives, for
a normalized state, the interaction energy as $U$ times the sum of the
individual double-occupation probabilities. `interaction_ket` counts
the pairs on a basis configuration. `no_double_occupation` removes
the interaction from the instantaneous action on a configuration with
no such pairs. Hopping can subsequently create double occupancy.

## On-site repulsion in the electron integrals

[`electronic_formula`](../QM/Hubbard/Integrals.lean) uses spatial
integral arrays $A_{pq}$ and $V_{pq,rs}$ and sums the spin indices,

$$
H_{\rm el}=
\sum_{pq,\sigma} A_{pq} c^\dagger_{p\sigma}c_{q\sigma}
+\tfrac12\sum_{pqrs,\sigma\tau} V_{pq,rs}
 c^\dagger_{p\sigma}c^\dagger_{q\tau}c_{s\tau}c_{r\sigma}.
$$

`electronic_adjoint` takes both arrays to their conjugate transposes.
For Hermitian arrays, `electronic_selfAdjoint` and
`electronic_sector_probability` give self-adjointness and conservation
of every number probability. The model takes the integral arrays as
inputs.

The operator order matters. Writing $T_{ik}=c_i^\dagger c_k$ for
spin-orbital labels $i,k$,
[`quartic_ordered`](../QM/Hubbard/Pair.lean) proves

$$
c_i^\dagger c_j^\dagger c_l c_k=T_{ik}T_{jl}-\delta_{kj}T_{il}.
$$

[`electronic_eq`](../QM/Hubbard/Embedding.lean) substitutes the hopping
matrix and $V_{pp,pp}=U$ with all other pair entries zero.
`local_pairLine` uses Pauli exclusion to eliminate the equal-spin
terms. The two remaining terms both give $D_p$, canceling the factor
$1/2$. `kinetic_dGamma` identifies the hopping term with the lift of
the spin-orbital matrix. At $U=0$, `free_slater` evolves each orbital
of a Slater state, and `free_transition` gives the exact determinant
of the corresponding one-body transition submatrix.

## Ordinary spin

[`spinUnit`](../QM/Hubbard/SpinUnits.lean) defines
$E_{\sigma\tau}=\sum_p c^\dagger_{p\sigma} c_{p\tau}$.
`spinUnit_electronic` proves that these generators commute with every
spin-independent integral Hamiltonian above. The key identity is
`pairLine_ordered`, expressing the spin-summed quartic as a product
of spin-summed transfers minus a contraction. This avoids assumptions
on the individual spin configurations.

In dimensionless units use $S^+=E_{\uparrow\downarrow}$,
$S^-=(S^+)^\dagger$ and
$S^z=(E_{\uparrow\uparrow}-E_{\downarrow\downarrow})/2$.
[`spin_ladder`, `spinZ_plus` and `spinZ_minus`](../QM/Hubbard/Spin.lean)
give $[S^+,S^-]=2S^z$ and $[S^z,S^\pm]=\pm S^\pm$.
`electronic_spin` and `grand_spin` give the commutation of all three
generators and $\mathbf S^2$ with the corresponding Hamiltonian.
These proofs allow arbitrary finite graphs.

## Staggered pairs and an exact tower of states

Choose complex weights $\chi_p$ and form

$$
P_p^\dagger=c^\dagger_{p\uparrow}c^\dagger_{p\downarrow},\quad
\eta^+=\sum_p\chi_p P_p^\dagger,\quad
\eta^-=(\eta^+)^\dagger,\quad \eta^z=(N-L)/2 .
$$

[`pair_projector` and `pair_norm`](../QM/Hubbard/LocalPair.lean)
give $P_p^\dagger P_p=D_p$ and
$\|P_p x\|^2=\Pr_x(D_p)$ on normalized inputs.
[`bond_eta`](../QM/Hubbard/Eta.lean) exhibits a factor
$\chi_p+\chi_q$ in the commutator of a bond with $\eta^+$.
If this sum vanishes on every listed bond (`Staggered`), then

$$
[H,\eta^+]=U\eta^+,\qquad
[K,\eta^\pm]=\pm(U-2\mu)\eta^\pm .
$$

These are `hamiltonian_eta`, `grand_eta` and `grand_etaMinus`.
They allow arbitrary bond strengths. A bipartite coloring gives
weights $\pm1$ by `signs_staggered`. At $\mu=U/2$ the raising
operator commutes with $K$ (`half_filling_symmetry`).

For $|\chi_p|=1$ (`UnitWeights`),
[`eta_ladder`, `etaZ_plus` and `etaZ_minus`](../QM/Hubbard/EtaAlgebra.lean)
prove the dimensionless pseudospin relations
$[\eta^+,\eta^-]=2\eta^z$ and
$[\eta^z,\eta^\pm]=\pm\eta^\pm$. `etaZ_conserved` and
`etaSq_conserved` show conservation of $\eta^z$ and the quadratic
Casimir. The algebraic statements concern the generators.

Let $v_n=(\eta^+)^n|0\rangle$. [`number_tower`, `interaction_tower`,
`grand_tower` and `evolve_tower`](../QM/Hubbard/Tower.lean) prove

$$
N v_n=2n v_n,\quad \sum_p D_p v_n=n v_n,\quad
K v_n=n(U-2\mu)v_n,\quad
e^{-iKs/\hbar}v_n=e^{-in(U-2\mu)s/\hbar}v_n .
$$

The first two identities hold for arbitrary weights. The last two use
staggering. For unit weights, [`lower_tower` and
`tower_norm_sq`](../QM/Hubbard/TowerNorm.lean) give

$$
\eta^-v_{n+1}=(n+1)(L-n)v_n,\qquad
\|v_n\|^2=n!\,\frac{L!}{(L-n)!}\quad(0\le n\le L).
$$

`tower_zero_iff` proves that the vector vanishes exactly for $n>L$.
`etaState` normalizes the physical range, and `etaState_orthonormal`
gives $L+1$ orthogonal unit vectors even when $U=2\mu$. This
family need not exhaust a fixed energy eigenspace.

[`etaState_singlet` and `etaState_pseudospin`](../QM/Hubbard/QuantumNumbers.lean)
place these normalized vectors in joint eigenspaces of the spin and
pseudospin operators. Ordinary spin has $S^z=0$ and
$\mathbf S^2=0$. Pseudospin has $\eta^z=n-L/2$ and
$\boldsymbol\eta^2=(L/2)(L/2+1)$. Thus the same vector is a
physical spin singlet and belongs to the maximal pseudospin multiplet.

## Local statistics of a normalized pair state

Fix $|\chi_p|=1$. For $x_n=v_n/\|v_n\|$ the two spin occupancies
agree with double occupation at every site. [`up_tower`, `down_tower`
and `remove_tower`](../QM/Hubbard/LocalTower.lean) reduce the action
of a local pair annihilator to

$$
\overline{\chi_p}P_p v_{n+1}=(n+1)(1-D_p)v_n.
$$

[`density_step`, `joint_step` and `coherence_step`](../QM/Hubbard/PairMoments.lean)
give exact recurrences from this identity.
[`pair_identities`](../QM/Hubbard/MomentLaws.lean) solves the joint
occupation and pair transfer recurrences simultaneously. For distinct
sites $p,q$, [`etaState_doublon`, `etaState_joint` and
`etaState_correlation`](../QM/Hubbard/Correlations.lean) prove

$$
\Pr(D_p)=\frac nL,\qquad
\Pr(D_pD_q)=\frac{n(n-1)}{L(L-1)},\qquad
\langle x_n,P_p^\dagger P_q x_n\rangle=
\overline{\chi_p}\chi_q\,\frac{n(L-n)}{L(L-1)} .
$$

The first two quantities are Born weights of projections. The third
is a complex off-diagonal correlation. At $2n=L$ its modulus is at
least $1/4$ for **every** pair of distinct sites, regardless of
separation (`half_filled_correlation`). This is a finite-size statement
uniform in $L$. The derivation uses no limit or approximation and
does not assert that the pair state is the ground state.

## Six states at half filling on two sites

Work in `QM.Hubbard.Dimer` with hopping $t$ and a single bond.
[`span_two`](../QM/Hubbard/Dimer.lean) proves that six ordered
configurations span the entire $N=2$ sector. Write $D_L,D_R$ for
the kets with a single pair at the left or right site. The spin-zero
coordinates $(x,y,z)$ multiply

$$
S=\frac{|↑,↓\rangle-|↓,↑\rangle}{\sqrt2},\qquad
D_+=\frac{D_L+D_R}{\sqrt2},\qquad
D_-=\frac{D_L-D_R}{\sqrt2}.
$$

The remaining three coordinates multiply the symmetric opposite-spin
combination, $|↑,↑\rangle$ and $|↓,↓\rangle$.
[`state_inner` and `state_injective`](../QM/Hubbard/DimerBasis.lean)
prove orthonormality and coordinate uniqueness.
[`singlet_iff` and `triplet_iff`](../QM/Hubbard/DimerSpin.lean)
classify the two subspaces by $\mathbf S^2$ eigenvalues $0$ and $2$.
The CAR signs in [`H_state`](../QM/Hubbard/DimerAction.lean) give

$$
H_{N=2}=
\begin{pmatrix}0&-2t&0\\-2t&U&0\\0&0&U\end{pmatrix}
\oplus 0_{3\times3}.
$$

[`equivalence` and `encode_hamiltonian`](../QM/Hubbard/DimerEncoding.lean)
give a linear isometry from the two-particle sector of the
[spinless Bose–Hubbard dimer](BoseHubbard.md) onto this spin-zero
subspace. The separated bosonic occupation maps to $S$ and each
doubly occupied bosonic ket maps to the corresponding onsite fermion
pair. The map intertwines the Hamiltonians on these sectors. The
statistics and particle-number ranges of the full Fock spaces differ.

## Energy levels, ground state and superexchange

Write $\Delta=\sqrt{U^2+16t^2}$ and $J=(\Delta-U)/2$.
[`two_energy_iff` and `singlet_levels`](../QM/Hubbard/DimerSpectrum.lean)
identify the full set of half-filled energy eigenvalues,

$$
E_{\rm triplet}=0,\qquad E_{\rm singlet}\in\{-J,U,U+J\}.
$$

This set description permits coincidences. At $tU\ne0$,
`triplet_iff_zero` proves that the entire zero eigenspace is the
triplet. For $t\ne0$, $U>0$, [`ground_energy` and
`first_excited`](../QM/Hubbard/DimerExchange.lean) order the two
lowest distinct energies as $-J,0$.

For $t\ne0$ and either sign of $U$, [`ground_norm`,
`ground_eigenvector` and `ground_ray`](../QM/Hubbard/DimerGround.lean)
give the unique ground ray with unit representative

$$
g=\frac{2tS+JD_+}{\sqrt{J\Delta}}.
$$

The weight of double occupation at either site is $J/(2\Delta)$.
The sum $J/\Delta$ is at most $4t^2/U^2$ for $U>0$.
[`variational_identity`](../QM/Hubbard/DimerVariational.lean)
expresses $\Delta(\langle H\rangle+J\|v\|^2)$ as a sum of
nonnegative squares. `variational_bound` holds throughout the
two-particle subspace, and `minimizing_iff` gives equality exactly
for scalar multiples of $g$ at nonzero hopping.

The identity $J(U+J)=4t^2$ yields a finite-coupling error bound at
every $U>0$ (`exchange_remainder` and `exchange_approximation`),

$$
0\leq\frac{4t^2}{U}-J=\frac{J^2}{U}\leq \frac{16t^4}{U^3}.
$$

## Time evolution, pair readout and spin exchange

[`encode_flow` and `flow_state`](../QM/Hubbard/DimerFlow.lean) give
the exact propagator in all six coordinates. The triplets stand still.
Starting in $S$, the probability of double occupation at either
specified site is

$$
\frac{8t^2}{U^2+16t^2}\sin^2\!\left(\frac{s\sqrt{U^2+16t^2}}{2\hbar}\right).
$$

At $U=t=0$ the probability is zero. [`singlet_statistics` and
`singlet_suppression`](../QM/Hubbard/DimerReadout.lean) use the
actual projections $n_{p↑}n_{p↓}$ and bound the sum over both sites
by $16t^2/U^2$ for $U\ne0$, uniformly in time.

Choose an energy $\varepsilon>0$, $t=\sqrt3\,\varepsilon$,
$U=4\varepsilon$ and $\tau=\pi\hbar/(4\varepsilon)$. At $\tau$,
`pair_superposition` takes $D_L$ to
$((i-1)D_L+(i+1)D_R)/2$, with equal pair probabilities.
At $2\tau$, `pair_transfer` gives $-D_R$. At $4\tau$, `revival`
returns every $N=2$ vector with its original phase.

[`register` and `register_iff`](../QM/Hubbard/DimerRegister.lean)
encode two qubits isometrically. The image consists exactly of
two-fermion states with no onsite pair. The first bit is the left
spin, and zero means spin up. [`quarter_state`](../QM/Hubbard/DimerGate.lean)
gives phase $i$ on $S$ and phase $1$ on the three triplets.
Consequently `sqrtSwap_pulse` implements

$$
V=\tfrac{1+i}2\,I+\tfrac{1-i}2\,\mathrm{SWAP}.
$$

`sqrtSwap_sq` and `swap_pulse` prove exact SWAP at $2\tau$ on all
input amplitudes. `no_leakage` proves zero probability of an onsite
pair at the end of the first pulse. The statement allows transient
double occupation during evolution.

## When the spin-only model is accurate

Let $R$ denote `register`. [`effective_register`](../QM/Hubbard/DimerEffective.lean)
proves that $H_{\rm spin}(K)=-K|S\rangle\langle S|$ acts on the
encoded spins as $\frac K2(\mathrm{SWAP}-I)$. The definition
extends this operator by zero on the orthogonal complement.
Write $V(s)=e^{-iHs/\hbar}$ and
$W_K(s)=e^{-iH_{\rm spin}(K)s/\hbar}$.

For $\Delta>0$, [`matched_error_sq`](../QM/Hubbard/DimerResidual.lean)
gives an exact check on the approximation at the true splitting,

$$
\|(V(s)-W_J(s))Rv\|^2
=|\langle S,Rv\rangle|^2
|e^{-i(U+J)s/\hbar}-e^{iJs/\hbar}|^2\,\frac J\Delta .
$$

For $U>0$, [`spin_approximation`](../QM/Hubbard/DimerApproximation.lean)
uses the general [Duhamel bound](Perturbation.md) to control the
additional error of the conventional exchange $4t^2/U$,

$$
\|(V(s)-W_{4t^2/U}(s))Rv\|
\le\left(\frac{4|t|}U+\frac{16t^4|s|}{U^3\hbar}\right)\|v\|.
$$

Fix $t\ne0$ and set $s=\theta\hbar U/(4t^2)$.
[`pulse_bound` and `pulse_uniform`](../QM/Hubbard/DimerLimit.lean)
bound the operator-norm error by $4|t|/U+4Ct^2/U^2$ for
$|\theta|\le C$ and prove uniform convergence as $U\to+\infty$.
The limiting operation multiplies the split singlet by $e^{i\theta}$
and preserves all triplets. Angles $\pi/2$ and $\pi$ give
`strong_repulsion_sqrtSwap` and `strong_repulsion_swap`.

## A Bell experiment with local fermionic detectors

For a site $p$, write $R_p=c^\dagger_{p↑}c_{p↓}$ and
$L_p=R_p^\dagger$. The four [`localUnit`](../QM/Hubbard/LocalSpin.lean)
operators are $R_p L_p,R_p,L_p,L_p R_p$ in row order. They obey the
matrix-unit multiplication and adjoint rules, commute across sites,
and conserve particle count. Linear extension gives `localSpin p A`
for any two-by-two complex matrix $A$. Its identity matrix acts as
the projector onto single occupancy.
[`onsite_unitary` and `onsite_inactive`](../QM/Hubbard/LocalAction.lean)
extend a local unitary by the identity on the empty and doubly
occupied states. [`joint_onsite`](../QM/Hubbard/DimerLocal.lean)
identifies the action on the register with $A\otimes B$.

Prepare $|↑,↓\rangle$, apply the exact exchange pulse of duration
$\tau$, then apply $\operatorname{diag}(1-i,1+i)/\sqrt2$ at the
left site and the spin flip $X$ at the right.
[`upDown_product`, `sqrtSwap_entangles`, `prepare_unitary` and
`prepare_phi`](../QM/Hubbard/DimerPreparation.lean) prove that the
input is a product of the two site spins, the pulse entangles them,
and the local corrections yield
$R|\Phi^+\rangle=(|↑,↑\rangle+|↓,↓\rangle)/\sqrt2$.

[`spinMeasurement`](../QM/Hubbard/LocalMeasurement.lean) turns a
spin setting into a binary projective measurement on the entire
Fock space. The positive event uses the single-occupancy block. Its
complement records the negative outcome, including any empty or
doubly occupied site. `spin_no_signalling` holds at all distinct
sites for every state. No outcomes are discarded.

For the preparation above, [`joint_probability` and
`unbiased`](../QM/Hubbard/DimerBell.lean) give

$$
\Pr(s,u\mid a,c)=\frac{1+su(a_xc_x+a_zc_z)}4,\qquad
\Pr(s\mid a)=\Pr(u\mid c)=\tfrac12,\qquad s,u\in\{-1,1\}.
$$

The [Bell chapter](Bell.md) uses left settings $Z,X$ and right
settings $(Z+X)/\sqrt2,(Z-X)/\sqrt2$. `Dimer.chsh_exact` gives the
score $2\sqrt2$ directly from the joint detector weights.
`Dimer.no_local_model` rules out one shared probability measure with
measurable local response means in $[-1,1]$ reproducing these four
correlations. The conclusion concerns this specified classical
factorization assumption.

## Calibration tolerance

Allow the prepared input ket $v$, the two pulse areas $st,sU$ and
all four analyzer directions to differ from their targets. Keep the
two final local correction gates exact. For a normalized $v$ define

$$
d=\|v-|↑,↓\rangle\|
+\frac2\hbar\left(|st-\tau\sqrt3\,\varepsilon|
+|sU-4\tau\varepsilon|\right).
$$

[`preparation_error`](../QM/Hubbard/DimerCalibration.lean) bounds
the distance to the target Bell state by $d$. The proof uses the
norms of hopping operators and occupancy projections in the full
Fock space, with a Duhamel estimate at the two pulse areas.
For each detector direction let $\delta_i$ be the Euclidean distance
between its intended and actual unit vectors in the $xz$ plane.
[`analyzer_distance`](../QM/Hubbard/Analyzer.lean) bounds the
operator-norm change of the signed detector by this chord distance.
[`score_error`](../QM/Hubbard/Score.lean) applies at any two
distinct sites. In the dimer, [`calibration_error` and
`robust_violation`](../QM/Hubbard/DimerTolerance.lean) give

$$
|\mathrm{CHSH}_{\rm actual}-2\sqrt2|\le 8d+2\sum_{i=1}^4\delta_i .
$$

One sufficient simultaneous tolerance (`explicit_tolerance`) permits
input norm error $1/100$, each absolute area error $\hbar/100$,
and each chord error $1/20$. Then $8d+2\sum_i\delta_i\le4/5$ and
the actual score exceeds two. `excludes_local_model` applies to the
actual correlations under that strict inequality. These constants
are sufficient bounds obtained here, with no optimization claim.

## Source passages

M. Medvidović and J. Robledo Moreno,
[Neural-network quantum states for many-body physics](https://arxiv.org/abs/2402.11014v2),
[Eqs. (42)](https://arxiv.org/html/2402.11014v2#S3.E42),
[(43)](https://arxiv.org/html/2402.11014v2#S3.E43) and
[(44)](https://arxiv.org/html/2402.11014v2#S3.E44) give the integral
form, uniform-coupling Hubbard model and CAR. The [indexed HTML
copy](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/2402.11014.html)
has catalog key `manybody/2402.11014`. The implementation permits
arbitrary real coupling on each listed bond. It treats explicit
Hamiltonians and their observables. Variational training of a neural
network lies outside this chapter.

S. Moudgalya, B. A. Bernevig and N. Regnault,
[Quantum Many-Body Scars and Hilbert Space Fragmentation](https://arxiv.org/abs/2109.00548),
[indexed Typst transcription, lines 683–741](https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.00548/main.typ#L683-L741),
gives the chemical-potential sign, generators and energy-shifting
commutator. [Lines 752–791](https://github.com/m-rui001/physics-typst-corpus/blob/97029c1e0098d287bdd73ccba964bb88a11e8dae/papers/2109.00548/main.typ#L752-L791)
describe the tower from vacuum. The final fully occupied ket in that
transcription specifies the configuration up to a scalar. With the
literal powers used in Lean the full-filling norm is $L!$, and a
unit vector requires normalization. This locator is a derived
transcription (`archive/2109.00548`).

The site-resolved correlation formulas are derived here from the CAR.
For historical context, see C. N. Yang,
[η pairing and off-diagonal long-range order in a Hubbard model](https://doi.org/10.1103/PhysRevLett.63.2144),
*Physical Review Letters* **63**, 2144 (1989).

S. A. Jafari, [Introduction to Hubbard Model and Exact Diagonalization](https://arxiv.org/abs/0807.4878),
[indexed extraction, lines 342–409](https://github.com/quantum-many-body-leaderboard/quantum-many-body-leaderboard/blob/f98923b811e2e8b76bb8ffd1bcebd13217828984/sources/0807.4878.txt#L342-L409),
Eqs. (31), (33), (36) and (37), treats the half-filled two-site
problem. In `manybody/0807.4878` the two columns interleave. In
particular the two roots occur on lines 369–372, before the zero
triplet level on line 400 in extraction order. The basis and signs
above come from the fixed CAR ordering.
The strong-coupling discussion gives $-4t^2/U$ as the leading
singlet energy. The explicit remainder and dynamical norm estimates
are derived here for two sites.

J. R. Taylor, N. L. Foulk and S. Das Sarma, [arXiv:2307.15177v2](https://arxiv.org/abs/2307.15177v2),
[lines 40–42](https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-15177/tex/2307-15177v2/main.tex#L40-L42)
and [123–136](https://github.com/ndthanh308/IntroDS_LAB/blob/0a6d15f17c06ef1d7351b02db23bf92c33332864/23127538_data/2307-15177/tex/2307-15177v2/main.tex#L123-L136),
discuss the entangling square root and a SWAP pulse in a Heisenberg
model (`july/2307.15177`). The exact Hubbard pulse and the isometry
to the bosonic sector, the preparation and the CAR detector
implementation above are derived here. [Bell.md](Bell.md) lists the
source passages for the CHSH conventions and bounds.
