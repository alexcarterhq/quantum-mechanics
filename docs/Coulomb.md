# Hydrogen on three-dimensional space

For a particle of mass $m>0$ with no spin degree of freedom and an
attractive point potential $V(x)=-k/|x|$, $k>0$, the self-adjoint Hamiltonian
on $L^2(\mathbb R^3,\mathbb C)$ has spectrum

$$
\sigma(H)=\left\{-\frac{\mathrm{Ry}}{N^2}:N=1,2,\ldots\right\}
   \ \cup\ [0,\infty),\qquad \mathrm{Ry}=\frac{mk^2}{2\hbar^2}.
$$

Every negative spectral value is an eigenvalue of complex multiplicity
$N^2$. The entire half-line $[0,\infty)$ is continuous spectrum, including
the threshold at zero. Self-adjointness excludes residual spectrum and
nonreal spectral values. The [spectral type theorem](../QM/Coulomb/SpectralType.lean)
proves that the continuum is purely absolutely continuous.

## Statements to check

```lean
import QM.Coulomb.AllCouplings
import QM.Spectral.Decay

open QM.Coulomb
#check rydberg_spectrum
#check full_spectrum
#check point_spectrum
#check continuous_spectrum
#check eigenspace_eq_modes
#check multiplicity
#check gap
#check spectral_decomposition
#check continuum_absolute_continuity
#check full_ac_iff
#check continuous_spectrum_all
#check repulsive_no_eigenvalues
#check all_ac_iff
#check QM.Spectral.autocorrelation_decay
```

The Lean index `n` starts at zero. The principal quantum number is
$N=n+1$. The Hamiltonian uses the fixed positive $\hbar$ in Physlib.
Mass is a model input and can be set to the reduced mass. No fine structure,
spin degeneracy, radiative corrections or applied fields are included.

| Principal number | Energy | Orbital states |
| ---: | ---: | ---: |
| 1 | $-\mathrm{Ry}$ | 1 |
| 2 | $-\mathrm{Ry}/4$ | 4 |
| 3 | $-\mathrm{Ry}/9$ | 9 |

The [full theorem](../QM/Coulomb/Spectrum.lean) rules out every other
energy below zero. For example $-\mathrm{Ry}/2$ belongs to the resolvent,
since it lies in the open gap between the first two levels.

## What an energy measurement can resolve

[The measurement theorems](../QM/Coulomb/Measurement.lean) hold for arbitrary
input vectors. Each level filter has rank $N^2$. The sum of the squared
norms of these filtered components is exactly the weight below zero. A
countable collection of nonnegative energies has zero weight, even if the
collection is dense. For any $E\ge 0$ and $R>0$, a normalized state can be
prepared with probability one in $(E-R,E+R)$ and probability zero at $E$.

The [general residual estimate](../QM/Spectral/Localization.lean) bounds the
probability outside this window by $\|(H-E)\psi\|^2/R^2$ for a normalized
domain vector. The [support proof](../QM/Spectral/Support.lean) also shows
why every neighborhood of a spectral point admits a nonzero input.

## Why there is no singular continuous part

For every square-integrable vector $x$, the scalar energy measure is

$$
\mu_x = \sum_{N=1}^\infty \|P_Nx\|^2 \,\delta_{-\mathrm{Ry}/N^2}
      + \rho_x(E)\,dE .
$$

Here $P_N$ is the full orbital projection at principal number $N$.
The function $\rho_x$ is the Radon–Nikodym derivative of the restriction
to $[0,\infty)$. Its existence is proved. A closed formula for the
continuum wavefunctions is outside this result. In particular, every
Lebesgue-null set of nonnegative energies, even an uncountable one, has
zero probability. The full law is absolutely continuous exactly when the
bound projection vanishes.

### The resolvent estimate

Write $H=K+V$ and fix a positive center $E$ and width $\delta$.
For $u=(H-E-i\delta)^{-1}y$ use the [bounded operator pencil](../QM/Coulomb/AC/Pencil.lean)

$$
F(s)y=(sK+V-E/s-i\delta)u.
$$

On the rectangle $1\leq\Re s\leq9/8$, $-1/8\leq\Im s\leq0$, the
[imaginary part](../QM/Coulomb/AC/Dissipation.lean) controls both
$\delta\|u\|$ and $E(-\Im s)\|u\|/4$ by $\|F(s)y\|$. The relative
kinetic energy estimate upgrades these to a uniform bound on
$\|y\|/\|F(s)y\|$ for nonzero $y$ at fixed $E,\delta$. Since $F(1)=1$,
[continuation](../QM/Coulomb/AC/Inverse.lean) gives invertibility throughout
the rectangle.

Now set $y=F(s)^{-1}x$ and $g(s)=\langle x,u\rangle$, linear in its
second slot. On the real edge $\Im g(r)=\delta\|u\|^2$. Cauchy's theorem
applied to $(s-1)(9/8-s)g(s)$ gives the
[uniform estimate](../QM/Coulomb/AC/Average.lean)

$$
\int_1^{9/8}(r-1)(9/8-r)\Im g(r)\,dr \leq \frac{3}{2E}\|x\|^2 .
$$

The zeros of the polynomial cancel the inverse-distance bound on the
vertical edges. Crucially, the right side is independent of $\delta$.

### From dilations to probabilities

For real $r$ the spatial dilation $D_r x(q)=x(rq)$ contracts the norm
when $r\geq1$. The [scaled equation](../QM/Coulomb/AC/Scale.lean) is
$(H-E)D_r u=rD_r x+i r\delta D_r u$. Testing this against the spectral
projection of $D_r x$ on $(E-\delta,E+\delta)$ gives an upper bound of
$2\delta\|u\|$ for the norm of the projected state.

Let $\nu_x$ be the integral of $\mu_{D_r x}$ on the same real edge with
weight $(r-1)(9/8-r)$. The [window estimate](../QM/Coulomb/AC/Mass.lean)
gives $\nu_x((E-\delta,E+\delta))\leq 6\|x\|^2\delta/E$. The
[interval argument](../QM/Coulomb/AC/Domination.lean) then proves
$\nu_x(B)\leq 6\|x\|^2 |B|/c$ for $B\subseteq[c,\infty)$, $c>0$.
This bound applies to the average. To recover the original state,
use $D_r x\to x$ as $r\downarrow1$. If the projection of $x$ on a
Borel set is nonzero, the projections of nearby dilates remain nonzero.
The [transfer theorem](../QM/Coulomb/AC/Continuity.lean) gives
$\mu_x\ll\nu_x$, hence absolute continuity on $(0,\infty)$ for either
sign of the coupling. The virial argument excludes an atom at zero
for attractive coupling.

## Repulsion, zero coupling and time dependence

For $k\leq 0$ the operator has spectrum $[0,\infty)$ with purely
absolutely continuous energy measures for every state. The sign
convention is $V=-k/|x|$. The [comparison proof](../QM/Coulomb/FreeBridge.lean)
identifies the closed kinetic operator with the Fourier multiplier
used in the scattering model, matching both mass and Planck constant.
The free operator has no eigenvalues.

For a putative eigenvector $u$ of energy $E$, the
[virial identities](../QM/Coulomb/Repulsion.lean) give kinetic and
potential expectations $-E\|u\|^2$ and $2E\|u\|^2$.
Both are nonnegative for $k\leq0$, so both vanish. The potential
then annihilates $u$, leaving a free eigenvector, which is impossible.
[Combining the cases](../QM/Coulomb/AllCouplings.lean) proves that
for any real $k$ a vector's law is absolutely continuous exactly when
its negative-energy projection is zero.

For any self-adjoint generator, the [autocorrelation](../QM/Spectral/Correlation.lean)
is the energy integral of $e^{-iEt/\hbar}$. For a continuum-selected
Coulomb vector $y$ this is the Fourier transform of its energy density
at frequency $t/(2\pi\hbar)$. As $|t|\to\infty$, its amplitude and
survival probability [tend to zero](../QM/Spectral/Decay.lean). This
conclusion applies equally to positive and negative time.

## How the proof works

### 1. Fix the Hamiltonian and its domain

Write $K=-C\Delta$ with $C=\hbar^2/(2m)$. On the Schwartz core, the
[kinetic argument](../QM/Coulomb/Kinetic.lean) treats the Fourier multiplier
and the [potential estimate](../QM/Coulomb/Operator.lean) uses Hardy's
inequality. The potential has relative bound zero with respect to $K$.
Kato–Rellich gives an essentially self-adjoint sum. Its closure is the
physical Hamiltonian. [Domain equality](../QM/Coulomb/Domain.lean)
shows $D(H)=D(\overline K)$, with $H\psi=\overline K\psi+V\psi$ and both
terms in $L^2$. This justifies comparing several couplings on one domain.

### 2. Locate the continuum and exclude embedded eigenvalues

Given $E\ge0$, choose a wave number at which the free kinetic symbol
equals $E$. A [smooth narrow packet](../QM/Coulomb/Packets.lean) there
has small kinetic residual. Translating its Fourier profile to the origin
preserves the position-space modulus and therefore the potential norm.
The relative bound controls this norm on the recentered packet. This gives
[normalized approximate eigenvectors](../QM/Coulomb/Continuum.lean)
with arbitrarily small $\|(H-E)\psi\|$.

To exclude genuine eigenvectors at these energies, set
$D_s\psi(x)=\psi(sx)$ for $s>0$. The [dilation identity](../QM/Coulomb/Virial.lean)
on $D(H)$ reads

$$
H D_s\psi=s^2 D_s H\psi+(s-s^2)D_s V\psi.
$$

Pair with another eigenvector $\phi$ of the same energy. Cancel $s-1$
before sending $s$ down to one. Strong continuity then gives

$$
\langle\phi,V\psi\rangle=2E\langle\phi,\psi\rangle .
$$

No derivative under dilations is assumed. Setting $\phi=\psi\ne0$ forces
$E<0$ by [strict negativity of the potential](../QM/Coulomb/ScatteringSpectrum.lean).
For a normalized eigenstate the two mean energies are $-E$ and $2E$.

### 3. Exhaust the bound states

PhyslibAlpha supplies explicit harmonic-polynomial and Laguerre modes,
their linear independence and their eigen-equations for the adjoint.
Essential self-adjointness identifies this adjoint with the physical closure.
To prove there are no missing states, fix $E<0$ and write
$\kappa=\sqrt{-E/C}$. Construct [auxiliary atoms](../QM/Coulomb/SturmAtom.lean)
of the same mass with couplings $k_N=2C\kappa N$. Their selected levels
all have energy $E$ and the same exponential scale $e^{-\kappa r}$.

* [Triangular inversion](../QM/Coulomb/SturmPolynomials.lean) of the Laguerre
  coefficients and [harmonic decomposition](../QM/Coulomb/Fischer.lean)
  generate the test functions $e^{-\kappa |x|}(x\cdot p)^j$ for every $p,j$.
* [Uniqueness from these moments](../QM/Coulomb/MomentDensity.lean)
  follows by advancing convergent Taylor expansions along each Fourier
  line and testing against Schwartz functions. Thus the **varying-coupling**
  [family is total](../QM/Coulomb/SturmDensity.lean).
* If $k_N\ne k$, [subtracting the two eigen-equations](../QM/Coulomb/SturmPair.lean)
  shows $\langle\phi_N,V\psi\rangle=0$. At a coinciding coupling the
  virial identity gives the same conclusion whenever the candidate
  state is orthogonal to the explicit modes.
* Totality would force $V\psi=0$ and hence $\psi=0$. This proves
  [quantization](../QM/Coulomb/Quantization.lean). Splitting off the
  finite-dimensional span leaves no orthogonal remainder, giving
  [exact multiplicity](../QM/Coulomb/Multiplicity.lean).

### 4. Exclude negative continuous spectrum

On a kinetic graph-norm bounded sequence, Fourier inversion yields a
uniform evaluation bound and a subsequence converging pointwise on the
smooth core. Locally, $1/|x|^2$ is integrable in three dimensions. At
infinity, $1/|x|$ becomes uniformly small. These estimates establish
[relative compactness of the potential](../QM/Coulomb/Compact/Relative.lean)
by graph approximation.

For $E<0$ the free shift $K-E$ is bounded below by $-E$. The compactness
argument gives a lower bound for $H-E$ on the orthogonal complement of
its kernel, even at eigenvalues. Its [closed range](../QM/Coulomb/Compact.lean)
excludes negative continuous spectrum. This step is logically independent
of the level formula.

## Reading

Grosche's [lectures on path integrals](https://arxiv.org/abs/hep-th/9302097)
give the Balmer energies and radial modes. The local TeX edition has
[the potential](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5245-L5255)
and [the discrete and continuum formulas](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/hep-th-9302097/hep-th-9302097.tex#L5564-L5593).
The Lean derivation uses operators and the fixed-energy family above.
The [source index](../literature/Claims.md#hydrogen) also locates textbook
passages on the virial split and orbital count.

## Does a bound wave packet return?

Yes, in norm. Write $P_j$ for the projection onto principal level
$j=1,2,\ldots$ and $P_-$ for the whole negative spectral sector.
For any square-integrable $\psi$, [the expansion](../QM/Coulomb/Expansion.lean)
gives

$$
 U(t)P_-\psi=\sum_{j=1}^{\infty} e^{i\,\mathrm{Ry}\,t/(\hbar j^2)} P_j\psi.
$$

At every time the squared norm of the omitted tail equals
$\|P_-\psi\|^2-\sum_{j=1}^N\|P_j\psi\|^2$. Define

$$
 T_N = \frac{2\pi\hbar}{\mathrm{Ry}}\operatorname{lcm}(1^2,2^2,\ldots,N^2).
$$

For $N\geq 1$ this is the [least positive time](../QM/Coulomb/Periods.lean)
at which all first $N$ phases equal one. The first three levels therefore
return together after 36 ground periods. A state with fewer occupied levels
can return sooner. We compare vectors, including their common phase.

The [recurrence estimate](../QM/Coulomb/Recurrence.lean) is

$$
 \|U(T_N)P_-\psi-P_-\psi\|^2
 \leq 4\left(\|P_-\psi\|^2-\sum_{j=1}^N\|P_j\psi\|^2\right).
$$

The right side tends to zero and $T_N$ tends to infinity. The same
sequence works for every bound vector. No claim about return times of
the continuum component follows from this argument.

## What can a trial wavefunction tell us?

For a unit vector in the Hamiltonian domain, write $m$ for its expected
energy and $v=\|(H-m)\psi\|^2$ for its energy variance. The
[gap inequality](../QM/Spectral/Gap.lean) gives

$$
 (m-E_N)(E_{N+1}-m)\le v
$$

for consecutive principal levels $E_N=-\mathrm{Ry}/N^2$. Equality holds
exactly on the sum of those two eigenspaces. The ground energy satisfies
Temple's bounds whenever $m<E_2$,

$$
 m-\frac{v}{E_2-m}\le E_1\le m.
$$

The [stability proof](../QM/Coulomb/Stability.lean) also gives an
experimental prediction about a ground-level energy measurement,

$$
 \mathbb P_\psi(E_1)\ge 1-\frac{m+\mathrm{Ry}}{3\,\mathrm{Ry}/4}.
$$

For example, when the energy excess is at most $0.0075\,\mathrm{Ry}$,
the probability is at least 99%. The trial vector can include continuum
weight. [Regression tests](../tests/Predictions.lean) check the numerical
constants as exact rational inequalities.

### Counting states in a trial space

Define $C(N)=N(N+1)(2N+1)/6$. The [counting theorem](../QM/Coulomb/Counting.lean)
gives the rank of the spectral projection through principal level $N$.
The [min-max theorem](../QM/Coulomb/MinMax.lean) uses arbitrary
$k$-dimensional trial spaces in the operator domain. If
$C(N-1)<k\le C(N)$, then every such space has a unit vector of mean
energy at least $E_N$. Some such space has all its unit vectors at or
below $E_N$. Therefore the least achievable upper bound is $E_N$.

| Variational indices $k$ | Principal level $N$ | Best upper bound |
| --- | --- | --- |
| 1 | 1 | $-\mathrm{Ry}$ |
| 2 through 5 | 2 | $-\mathrm{Ry}/4$ |
| 6 through 14 | 3 | $-\mathrm{Ry}/9$ |
| 15 through 30 | 4 | $-\mathrm{Ry}/16$ |

The [dual statement](../QM/Coulomb/MaxMin.lean) allows fewer than $k$
orthogonality constraints. Excluding the lower shells yields the
largest achievable lower bound, also $E_N$.

## Which states return exactly?

[Exact periodicity](../QM/Coulomb/Periodic.lean) requires a finite
superposition of bound levels. This criterion is unchanged when the
final vector may differ by a common phase. To see the necessity,
fix a nonzero time $t$ and phase $z$. The scalar energy law must be
concentrated on the energies satisfying $e^{-itE/\hbar}=z$.
The [phase condition](../QM/Spectral/Periodic.lean) selects a countable
set. It carries zero continuum weight and has only finitely many
energies in $[-\mathrm{Ry},0]$. Conversely, the common periods above
produce exact vector returns on any finite collection of shells.

### An explicit example of approximate return

Choose any $0<q<1$ and assign probability $(1-q)q^n$ to the level
with principal number $n+1$. The [preparation theorem](../QM/Coulomb/Preparation.lean)
constructs a normalized vector with these probabilities. Each level has
positive probability, which rules out every exact return of the ray.
After retaining $N$ levels, the squared error is exactly $q^N$ and the
squared return error at $T_N$ is bounded by $4q^N$.
See [the complete example](../QM/Coulomb/Geometric.lean).

### How close can a state return?

Write $P_b$ for the negative-energy projection and $P_c=1-P_b$ for
the continuum projection. For a normalized initial vector $x$, set
$p=\|P_c x\|^2$. [Weak decay](../QM/Coulomb/Escape.lean) means that
$\langle y,U(t)P_c x\rangle$ tends to zero as $|t|$ tends to infinity,
for every fixed test vector $y$. The norm of the escaping component
remains $\sqrt p$.

The [sharp return theorem](../QM/Coulomb/ReturnLimit.lean) gives

$$\liminf_{t\to+\infty}\|U(t)x-x\|^2=2p.$$

Indeed the continuum error approaches $2p$, even uniformly over unit
phases applied to the target vector. The bound part contributes a
nonnegative squared error that tends to zero along the common times
$T_N$. Thus arbitrarily accurate late returns, with or without a phase,
occur exactly when $p=0$. This includes the case of infinitely many
occupied bound levels. For a repulsive potential or a free particle
$p=1$ for every normalized state.

## What would a detector see at late times?

Normalize $x$ and let $p=\|P_c x\|^2$. For every tolerance
$\varepsilon>0$, the [ionization theorem](../QM/Coulomb/Ionization.lean)
gives a radius $R_0$ such that for each $R\ge R_0$ there is a time
$T_R$ with

$$\left|\int_{|q|\ge R}|(U(t)x)(q)|^2\,dq-p\right|<\varepsilon
\qquad (|t|\ge T_R).$$

The time threshold is allowed to grow with $R$. In Lean,
`lateAperture` uses `Filter.curry` to put these quantifiers in order.
Taking the radius to infinity first gives zero for every state.
The theorem also recovers the bound component in the $L^2$ norm
through the aperture, including its phase.

1. [Graph compactness](../QM/Coulomb/LocalCompact.lean) follows from
   comparison with the auxiliary Coulomb multiplier at coupling one.
   On a ball of radius $R$, $1\le R/|q|$ almost everywhere.
   The auxiliary operator works even at physical coupling zero.
   The cutoff itself is an infinite-rank projection on a nonempty ball.
2. [Local decay](../QM/Spectral/GraphDecay.lean) converts weak decay
   to norm decay after the measurement. The orbit stays bounded in
   the Hamiltonian graph norm. A sequence violating decay would have
   a convergent image subsequence whose only possible limit is zero.
   A density argument removes the domain assumption.
3. [Uniform localization](../QM/Coulomb/Localization.lean) follows
   by approximating the bound part with finitely many principal levels.
   Each term acquires only a unit phase. Unitarity controls the discarded
   norm for all times at once.

The [converse statements](../QM/Coulomb/Confinement.lean) distinguish
three observations. Vanishing signal in every bounded region means
the bound part is zero. Uniform confinement to within every tolerance
means the continuum part is zero. Arbitrarily accurate returns in
norm also characterize the latter case.

See the [source note on the RAGE theorem](Notes.md) for the
distinction between pointwise and time-averaged decay.

## Peak and average survival probability

The probability of passing a test for the original normalized vector
is $S(t)=|\langle x,U(t)x\rangle|^2$. Let $p_n$ be the probability of
the shell of principal number $n+1$, summed over its degeneracy.

| Measurement | Value |
|---|---|
| [Late upper limit](../QM/Coulomb/Survival.lean) of $S(t)$ | $(\sum_n p_n)^2=(1-p)^2$ |
| [Long-time average](../QM/Coulomb/Mean.lean) of $S(t)$ | $\sum_n p_n^2$ |

For example, a normalized geometric superposition with $q=1/2$
has a late upper limit of one and an average of one third. The state
has no nonzero exact period. A purely continuous spectrum gives zero
for both quantities in this model.

The average uses $t=T u$ with $u$ uniformly distributed on $(0,1]$,
equivalent to averaging from zero to $T$ for $T>0$. Both signs of $T$
are covered. [Wiener’s theorem](../QM/Spectral/Wiener.lean) holds here
for any self-adjoint Hamiltonian. At fixed energies $E,F$, the time
average of the relative phase tends to zero unless $E=F$. Dominated
convergence therefore leaves just the mass of the diagonal for the
product of two independent copies of the energy law. The
[collision formula](../QM/Spectral/Collision.lean) expresses this mass
as the sum of squared point probabilities, including when the
continuous part is singular.
