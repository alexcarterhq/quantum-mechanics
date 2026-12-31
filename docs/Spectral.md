# Long-time averages of transition probabilities

Prepare a normalized state $x$ and measure the transition probability to
a normalized state $y$. Its long-time average depends only on the energy
eigenspaces.

Let $T$ be self-adjoint on a complex Hilbert space. Write $U(t)=e^{-itT/\hbar}$
for the evolution and $P_E$ for the projection onto the eigenspace at $E$.
The average in either time direction satisfies

$$
\lim_{\tau\to\pm\infty}
  \int_0^1 |\langle y,U(\tau u)x\rangle|^2\,du
  =\sum_{E\in\mathbb R}|\langle y,P_E x\rangle|^2.
$$

The [transition theorem](../QM/Spectral/TransitionMean.lean) works for
all vectors. The sum over energies converges and has countable support.
For a degenerate energy, add the amplitudes in that eigenspace before you
take the squared modulus. With $y=x$ the result is the probability that two
independent energy measurements agree. See the [hydrogen application](Coulomb.md#peak-and-average-survival-probability).

## Proof of the limit

1. [The phase average](../QM/Spectral/PhaseMean.lean) vanishes for
   every nonzero energy difference. A uniform bound of one lets us
   integrate over two arbitrary finite Borel energy measures.
2. [The product integral](../QM/Spectral/Wiener.lean) selects the
   diagonal. Its [mass](../QM/Spectral/Collision.lean) is a sum of
   products of the measures of individual energies.
3. [Linearity and conjugation](../QM/Spectral/TimePair.lean) and the
   complex polarization identity apply this fact to arbitrary matrix
   elements of both the evolution and its spectral projections.

## The continuous subspace

[The RAGE criterion](../QM/Spectral/RAGECriterion.lean) says the
following conditions on $x$ are equivalent.

* $P_E x=0$ for every real $E$.
* For every compact linear operator $K$, the mean squared norm
  $\int_0^1\|K U(\tau u)x\|^2\,du$ tends to zero as $|\tau|$ grows.
* The same holds for every bounded $K$ compact on sets bounded in
  the graph norm of $T$.

The [orbit argument](../QM/Spectral/GraphOrbit.lean) proves total
boundedness of the observed orbit even outside the generator domain.
A [finite set of probes](../QM/Spectral/CompactMean.lean) then controls
the squared norm up to arbitrary accuracy. For the converse use the
rank-one operator $z\mapsto\langle x,z\rangle x$.

The mean statement includes singular continuous distributions. On
[absolutely continuous energy bands](../QM/Spectral/GraphDecay.lean)
the norm itself tends to zero in both time directions. In particular,
the [Coulomb application](../QM/Coulomb/LocalDecay.lean) proves spatial
escape with a bounded detector, using graph compactness of the cutoff.
See [the source note](Notes.md) for the required correction to the
compactness claim in the lecture text.

## Multiplicity in one cyclic subspace

Let $T$ be self-adjoint, $P$ its spectral measure and
$\mu_z(B)=\|P(B)z\|^2$. Write $C(v)$ for the closed linear span of
$P(B)v$ over the Borel sets. The [cyclic theorem](../QM/Spectral/Cyclic.lean)
proves

$$
w,z\in C(v),\qquad\mu_z\ll\mu_w\quad\Longrightarrow\quad z\in C(w).
$$

The common cyclic subspace matters. In two orthogonal copies of the
same system one can find nonzero vectors with the same energy law
whose entire spectral orbits remain orthogonal.

The [resolvent version](../QM/Spectral/CyclicResolvent.lean) permits
the hypothesis that $w,z$ belong to the closed span of the powers of
$(E-T)^{-1}$ applied to $v$ for a single real resolvent point $E$.
The projection onto $C(v)$ commutes with the evolution, hence preserves
the exact generator domain and commutes with the resolvent there.

The proof uses a regularized inverse. Given $\delta>0$, choose a
[bounded Borel multiplier](../QM/Spectral/CyclicApproximation.lean)
with $\|f(T)v-w\|<\delta^2$. On $A=\{|f|<\delta\}$ the state $w$ has
$\|P(A)w\|\leq\delta^2+\delta\|v\|$. Outside $A$ the
[reciprocal](../QM/Spectral/CyclicCutoff.lean) is bounded by
$1/\delta$, so $(1-P(A))v$ is within $\delta$ of $C(w)$.
[Absolute continuity](../QM/Spectral/CyclicMeasure.lean) makes
$\|P(A)z\|$ small as well. If $z\perp C(w)$, the
[inner product estimate](../QM/Spectral/CyclicWindow.lean) forces
$\langle z,v\rangle=0$. Repeating this for $P(B)z$ gives
$z\perp C(v)$. Applying that argument to the component of $z$
orthogonal to $C(w)$ proves the assertion.

## Pure point spectrum and recurrence

For any self-adjoint generator the following conditions on the vector $x$
are equivalent.

* $x$ is a [pure point vector](../QM/Spectral/PointSpace.lean).
  It is the [unconditional sum](../QM/Spectral/AtomicSum.lean)
  $\sum_E P(\{E\})x$ of its sharp energy components. Only countably
  many terms are nonzero for each vector.
* Its [orbit has compact closure](../QM/Spectral/OrbitCriterion.lean).
* For every $\varepsilon>0$ there is an $L>0$ such that every interval
  $[a,a+L]$ contains a time $t$ with
  $\|U(t)x-x\|<\varepsilon$. These are returns of the vector itself,
  including its phase.

[Finite spectral sums](../QM/Spectral/PointOrbit.lean) have precompact
orbits because each phase varies on a circle. The norm of the tail is
constant over time. Conversely, a precompact continuous component must
vanish by the mean escape estimate applied to the identity on its orbit.
The [recurrence proof](../QM/Spectral/Recurrence.lean) uses a finite
cover of the orbit by balls centered at finitely many times. In the
reverse direction, the returns reduce the approximation problem to the
continuous image of a compact time interval.
