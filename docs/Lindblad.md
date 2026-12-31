# Open quantum dynamics in finite dimension

A finite-dimensional Lindblad equation has a unique solution for all
real times. The solution preserves the trace. For nonnegative times,
it also defines a quantum channel.

Import [`QM.Lindblad`](../QM/Lindblad.lean). Most results use the namespace
`QM.Lindblad.Model`. Choose a time-independent Hermitian energy matrix \(H\),
a positive \(\hbar\) and a finite family of jump operators \(L_a\).
The family may be empty. Multiply each jump operator by the square root
of its nonnegative rate. Then \(H/\hbar\) has units of inverse time and
\(L_a\) has units of inverse square root of time.

## The master equation

The map `generator` acts on every complex square matrix of the given size.
The theorem `generator_eq` gives

\[
 {\cal L}(X)=-\frac{i}{\hbar}[H,X]
 +\sum_a\left(L_aXL_a^\dagger
 -\frac12(L_a^\dagger L_aX+XL_a^\dagger L_a)\right).
\]

Write \(A=-iH/\hbar-\tfrac12\sum_a L_a^\dagger L_a\).
The form `generator_apply` is \(AX+XA^\dagger+\sum_a L_aXL_a^\dagger\).
The matrix exponential of the superoperator gives `flow`,
\(\Phi_t=\exp(t{\cal L})\). Theorems `master_equation`,
`existsUnique_solution` and `flow_eq` give a global solution, uniqueness
and a way to identify any explicit solution. Theorems `generator_trace`
and `flow_trace` prove trace conservation on the full real axis.

## Why forward evolution is a channel

For \(s\ge0\) the map

\[
 F_s(X)=(I+sA)X(I+sA)^\dagger+s\sum_a L_a X L_a^\dagger
\]

is completely positive by `step_cp`. Its exact expansion in `step_expansion`
is \(I+s{\cal L}+s^2 A(\cdot)A^\dagger\). In particular `step_trace`
retains the finite-step trace defect \(s^2\operatorname{Tr}(AXA^\dagger)\).

* `QM.Lindblad.product_limit` proves \(F_{1/n}^{\,n}\to\exp(F'_0)\) for
  a differentiable curve through the identity in a real Banach algebra.
  The inverse function theorem gives a local logarithm with derivative
  the identity. Taking \(n\log F_{1/n}\) then exponentiating gives the limit.
* `step_limit` applies this argument to \(F_{t/n}^{\,n}\), in the norm
  induced by the Euclidean operator norm on matrices. `QM.Lindblad.cp_closed`
  proves that complete positivity survives the limit via the Choi criterion.
* `flow_cp` uses \(t\ge0\). Together with trace conservation this constructs
  `channel t : CPTPMap d d` for `t : ℝ≥0`. Theorems `channel_zero`,
  `semigroup` and `state_add` give the time-composition laws. Theorem
  `remote_marginal` shows that acting locally preserves the other
  subsystem's reduced state, including for entangled inputs.

An inverse exists as a linear map on matrices. Negative-time evolution
has no general positivity guarantee. Assuming the model specifies a
Markovian law is a physical input. We do not derive the approximation
from a microscopic bath.

## Stationary states and measurements

`Stationary` means invariance at every nonnegative time.
`stationary_iff` gives the equivalent equation \({\cal L}(\rho)=0\).
`exists_stationary` proves existence for every nonempty finite basis.
If the compact convex image of density matrices under the generator
missed zero, a real linear functional would separate it from zero.
At a state maximizing this functional the initial right derivative
would be strictly positive, contradicting maximality. The identity
channel illustrates why uniqueness requires additional hypotheses.

`flow_duality` identifies the Heisenberg flow by
\(\operatorname{Tr}(\Phi_t(X)B)=\operatorname{Tr}(X\Phi_t^*(B))\).
`heisenberg_eq` and `observable_derivative` prove the observable equation
with generator \(A^\dagger B+BA+\sum_a L_a^\dagger B L_a\).
`heisenberg_one` and `conserved_iff` characterize constants of motion.

For a finite POVM \(E\), `pullback` constructs the POVM of effects
\(\Phi_t^*(E_i)\). `pullback_born` proves equality of the full outcome
distributions and `pullback_record` recovers the same classical register
by discarding the system after the positive-square-root instrument.
This only establishes equivalence of outcome statistics. `weight_eq`
and `weight_derivative` give the observable rate of change of each
probability, including a differentiable continuation through \(t=0\).
`conserved_measure` handles POVMs whose effects are constants of motion.

## Faithful stationary states and fixed observables

Assume there is a **faithful** stationary density \(\rho\), so its
matrix is positive definite. For the dual generator \(\mathcal L^*\),
`Model.dissipation` proves the bilinear extension of

\[
\mathcal L^*(B^\dagger B)
-\mathcal L^*(B)^\dagger B-B^\dagger\mathcal L^*(B)
=\sum_a [B,L_a]^\dagger[B,L_a].
\]

If \(\mathcal L^*(B)=0\), the expectation in \(\rho\) of the right-hand
side vanishes. Faithfulness forces every commutator to vanish. Applying
this argument to \(B^\dagger\) handles the adjoints of the jumps.
`Model.frigerio` concludes that the fixed algebra is exactly the joint
commutant of \(H,L_a,L_a^\dagger\). `Model.peripheral_iff` also treats
eigenoperators of purely imaginary eigenvalue.

`Model.unique_iff_scalar` proves that \(\rho\) is the unique stationary
density precisely when the joint commutant consists of scalars.
In that case `Model.solve_poisson` gives a unique centered solution of
\(\mathcal L^*(A)=B-\operatorname{Tr}(\rho B)I\) for each \(B\).
`Model.kernel_scalar` shows that every matrix killed by the state
generator is a scalar multiple of \(\rho\). The converse uses invariance
of \(C\rho C^\dagger\) for \(C\) in the commutant and polarization.
Faithfulness is central in these arguments. The amplitude-damping
example has a rank-one stationary state and is solved separately.

## When every initial state approaches equilibrium

For a faithful stationary \(\rho\), `Model.relaxation_iff_unique`
proves that every initial density tends to \(\rho\) if and only if
\(\rho\) is the unique stationary density. This is a continuous-time,
finite-dimensional statement. Its proof also gives a uniform bound.

Let \(B_t=\Phi_t^*(B)\) and \(q_\rho(B)=\operatorname{Tr}(\rho B^\dagger B)\).
By stationarity and the commutator identity, `Model.quadratic_derivative` gives

\[
\frac{d}{dt}q_\rho(B_t)=-\sum_a q_\rho([B_t,L_a]).
\]

Suppose the joint commutant consists of scalars. For a purely imaginary
eigenvalue of \(\mathcal L^*\), both \(B^\dagger B\) and \(BB^\dagger\)
are scalar for the corresponding eigenoperator. Cyclicity of the trace
then forces the frequency to vanish (`Model.imaginary_eigenvalue_zero`).
The centered orbits on which \(q_\rho\) stays constant form an invariant
subspace. A nonzero such subspace would contain an eigenoperator.
`Model.constant_quadratic_zero` rules this out.

Compactness of the centered unit sphere yields a common \(T>0\) and
\(0\le c<1\). For all \(t\ge0\) and all \(B\) with
\(\operatorname{Tr}(\rho B)=0\), `Model.geometric_decay` proves

\[
q_\rho(B_t)\le c^{\lfloor t/T\rfloor} q_\rho(B).
\]

The proof establishes existence of \(T,c\) without a numerical estimate.
`Model.superoperator_limit` gives convergence in operator norm to the
map \(X\mapsto\operatorname{Tr}(X)\rho\). `Model.relaxes` and
`Model.equilibrium_statistics` specialize this to physical states and
to the probability of each outcome of any finite POVM.

## Which generators give channels?

Assume a nonempty finite basis of size \(d\).
`QM.Lindblad.gksl` proves that **every** forward exponential
\(\exp(tD)\) of a fixed complex-linear map \(D\) is completely
positive and trace preserving exactly when \(D\) has Lindblad form.
For any fixed positive \(\hbar\) the representation uses a traceless
Hermitian \(H\) and \(d^2\) traceless jumps, with zero jumps allowed.
This is an upper bound, with no claim of minimality.

`QM.Lindblad.channel_generator_iff` gives a test on \(D\) alone.
Use output/input indexing for the Choi matrix \(C\) of \(D\). Write
\(\Omega=\sum_i |i,i\rangle\), \(Q=\Omega\Omega^\dagger/d\) and
\(P=I-Q\). The three conditions are

1. \(\operatorname{Tr}(D(X))=0\) for every \(X\).
2. \(C=C^\dagger\).
3. \(PCP\) is positive semidefinite.

`Structure.tangent_conditions` derives these facts from any right-hand
channel tangent at the identity. For \(s>0\) compress the difference
quotient to eliminate the Choi matrix \(\Omega\Omega^\dagger\) of
the identity. The compressed matrices are positive before taking
the limit.

Conversely `Structure.column_split` resolves \(C\) into \(PCP\) and
\(W+W^\dagger\), where \(W=CQ-QCQ/2\).
`Structure.driftOf_choi` realizes \(W\) as the Choi matrix of left
multiplication by a matrix \(A\). The compressed part gives a CP map
by `Structure.noise_cp` and has a finite Kraus representation.
`Structure.drift_sum` obtains \(A+A^\dagger=-\sum_a L_a^\dagger L_a\)
from trace annihilation. The recovered energy is
\(i\hbar(A-A^\dagger)/2\).

`Structure.represent_traceless` supplies the trace-zero convention.
Within this convention, `Structure.energy_unique` at fixed \(\hbar\)
and `Structure.gain_unique` determine the energy and the CP gain
map, even when two jump lists have different lengths. Individual
jump lists still have freedom, for example permutation of the labels.

## Continuous semigroups and finite measurement tests

`QM.Lindblad.semigroup_iff_lindblad` starts with a family
\(T_t\) of channels for \(t\ge 0\). Its hypotheses `IsMarkov` are
\(T_0=I\), \(T_{s+t}=T_s\circ T_t\), and continuity at zero on
every pure input. The conclusion is equality of the whole family
with a single `Model.channel` at the specified positive \(\hbar\).
No generator or differentiability is assumed.

1. `Continuity.density_span` shows that pure-state densities span
   all complex matrices. `Continuity.pure_limit_iff` upgrades pointwise
   convergence on these inputs to convergence in superoperator norm.
2. `Continuity.local_doubling` uses the local logarithm of the
   semigroup near \(I\). Repeated halving gives a sequence
   \(u_n\downarrow0\) with \(T_{u_n}=\exp(u_nD)\) for a common \(D\).
3. `Continuity.exponential` rounds any \(t\ge0\) upward to the next
   multiple of \(u_n\). The semigroup law and continuity at zero
   now imply \(T_t=\exp(tD)\). The previous section applies.

For a pure preparation \(\psi\) let \(P_\psi=|\psi\rangle\langle\psi|\).
`returnTest` is the two-outcome POVM with effects \(P_\psi\) and
\(I-P_\psi\). If \(p=\operatorname{Tr}(\rho P_\psi)\), `return_bound` gives
\(\|\rho-P_\psi\|_{\mathrm{HS}}^2\le 2(1-p)\), where HS denotes the
Hilbert–Schmidt norm.

* `probes_exist` chooses \(d^2\) pure preparations whose density
  matrices form a basis. This finite list is independent of the dynamics.
  For an ordered basis `Polarization.probes` gives a specific list.
  Use all basis kets and, for each \(i<j\), the two normalized
  superpositions \((|i\rangle+|j\rangle)/\sqrt 2\) and
  \((|i\rangle+i|j\rangle)/\sqrt 2\). Theorems `Polarization.real_part`
  and `Polarization.imag_part` recover the matrix units by linear
  combinations of these projectors.
* Assume a family of CPTP maps obeys the composition law. By
  `Probes.gksl`, Lindblad form is equivalent to the survival probabilities
  of these \(d^2\) probes tending to one as \(t\downarrow0\).
  The identity at zero follows too. Each limit is an exact hypothesis
  about arbitrarily short positive times.
* `Probes.transition_injective` shows that testing each input against
  every probe projector determines a channel from \(d^4\) probabilities.
  `Probes.initial_rate` gives the initial right slopes of these
  transitions. Equal slopes imply equal generators and equal
  semigroups in `Probes.determines_generator` and
  `Probes.determines_channel`. `Probes.determines_energy` identifies
  the traceless energy and gain map at fixed \(\hbar\).

These are identifiability statements with exact data. No finite-sample
confidence interval or stable numerical inverse is asserted.

## Escape and repeated measurements

Prepare a pure state with density \(P\). The initial rate of loss from
this ray is

\[
\Gamma=\sum_a \|(I-P)L_aP\|_{\mathrm{HS}}^2.
\]

`Model.escape_rate` gives the right limit of the failure probability
divided by elapsed time. In `Model.escape_trace` the Hamiltonian cancels.
`Model.escape_eq_zero` identifies zero rate with each jump mapping
the ray into itself. Even at zero rate the Hamiltonian can move the
state at higher order in time.

Under ideal instantaneous projective tests spaced by \(t/n\),
`Model.accept_pow` computes the unnormalized all-success branch,
including the case of zero weight. `Model.survival_eq` gives its
probability \(p(t/n)^n\) from the single-test return probability \(p\).
`Model.monitoring_limit` proves the limit \(e^{-\Gamma t}\).
For \(t>0\), `Model.perfect_monitoring_iff` characterizes convergence
to one exactly. This conclusion assumes the same Markovian dynamics
continues down to arbitrarily short time steps.

## Single-qubit examples

`Model.flow_eigenvector` exponentiates a possibly complex generator
eigenvalue, without assuming the generator is diagonalizable. The
following two cases admit explicit decompositions into modes.

* `Damping.model` has \(H=0\) in a rotating frame and the only jump
  \(\sqrt\gamma\,|0\rangle\langle1|\). `Damping.flow_eq` gives the
  full solution. The excited population obeys
  \(\rho_{11}(t)=e^{-\gamma t}\rho_{11}(0)\), while coherences are
  multiplied by \(e^{-\gamma t/2}\). For \(\gamma>0\),
  `Damping.relaxes` proves convergence of every state to
  \(|0\rangle\langle0|\) and `Damping.stationary_iff` gives uniqueness.
  For the excited input `Damping.monitored_excited` gives the exact
  survival probability \(e^{-\gamma t}\) for every \(n\ge1\).
  `Damping.excited_escape` identifies \(\Gamma=\gamma\).
* `Damping.complete` and `Damping.kraus` identify the two operators
  \(K_0=\operatorname{diag}(1,e^{-\gamma t/2})\) and
  \(K_1=\sqrt{1-e^{-\gamma t}}\,|0\rangle\langle1|\).
  `Damping.emitted` computes the unnormalized click branch, including
  the zero-probability case. `Damping.population_balance` proves that
  its weight plus the excited outcome probability of `readout` equals
  the initial excited outcome probability. This is the jump-counting
  interpretation of this particular Kraus realization.
* `Phase.model` uses \(\sqrt{\gamma/2}\,Z\) as its only jump.
  `Phase.channel_eq` identifies its complete channel with the existing
  random Pauli flip `QM.Dephasing.channel`. For \(\gamma>0\),
  `Phase.stationary_iff` describes all invariant states as precisely
  the diagonal densities. `Phase.zero_rate` gives the identity channel.

## Reading

D. A. Lidar, [*Lecture Notes on the Theory of Open Quantum Systems*](https://arxiv.org/abs/1902.00967),
catalog `reformatted/1902.00967`, `ToOQS_lectures.tex`,
[lines 2651–2761](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2651-L2761)
for the Markovian generator, exponential semigroup and short Kraus step.
Here \(\hbar\) is explicit. The local logarithm proof of the product
limit and the separation proof of invariant-state existence are
independent arguments in the formalization.

In the [same notes, lines 2795–2873](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L2795-L2873)
the dephasing coefficient multiplying \(Z\rho Z-\rho\) is the author's
\(\gamma\). Our `Phase` parameter is twice that coefficient, so that
it directly denotes the coherence decay rate. The amplitude-damping
rate agrees with the notes.

* [arXiv:2404.17577](https://arxiv.org/abs/2404.17577), catalog
  `proof/2404.17577`, `source0.tex` lines 196–204, gives the observable
  form and finite-volume exponential dynamics.
* [arXiv:2401.00131v3](https://arxiv.org/abs/2401.00131v3), Appendix A,
  Lemma 10, states existence of a physical steady state. The catalog
  locator `preprint/2401.00131`, `2401.00131v3.txt` lines 1148–1150,
  is an extracted text with line breaks inside words.
* [arXiv:2512.19922v2](https://arxiv.org/abs/2512.19922v2), catalog
  `proof/2512.19922`, [`source0.tex` lines 2188–2227](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/191521/source0.tex#L2188-L2227),
  gives the Frigerio criterion and its commutator argument.
  [Lines 2039–2063](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/191521/source0.tex#L2039-L2063)
  discuss the purely imaginary spectrum and give convergence to a
  unique faithful steady state as item 3 of the proposition on
  irreducible Markovian maps. The centered Poisson equation, polarization
  argument and proof of geometric decay by compactness are our derivations.
* [arXiv:2512.04066](https://arxiv.org/abs/2512.04066), catalog
  `proof/2512.04066`, `source0.tex` lines 129–131 and 194–205, gives
  the semigroup definition and states the finite-dimensional
  Gorini–Kossakowski–Sudarshan–Lindblad theorem. The Choi decomposition
  and trace-zero convention above are proved directly in Lean. The
  infinite-dimensional examples in that paper require domain analysis
  beyond this result.
* The [abstract of Hayden and Sorce, arXiv:2108.08316](https://arxiv.org/abs/2108.08316)
  discusses a canonical Hamiltonian and traceless jumps in a broader
  setting. This is an abstract-only reading lead. Our proofs of
  gauge-fixed uniqueness, the finite survival test and transition
  identifiability use the elementary arguments described above.
  The repeated-measurement limit follows directly from the verified
  generator and product formula.
