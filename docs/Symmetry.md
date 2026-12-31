# Quantum symmetries and time reversal

Consider a spin prepared along $+z$ in a field coupled to $\sigma_x$.
Time reversal sends the spin to $-z$. It also reverses the sign of the
field coupling. For $H_\omega=\hbar\omega\sigma_x/2$ the resulting prediction is

$$
\Theta U_\omega(t)x=U_{-\omega}(-t)\Theta x,\qquad
\Theta(a,b)=(-\bar b,\bar a).
$$

[`spin_evolution`](../QM/Symmetry.lean) uses the [spin Hamiltonian](../QM/Spin.lean)
and the [bounded operator exponential](../QM/Dynamics.lean). The declarations in
this chapter live in `QM.Symmetry`. Time is real, $\hbar>0$ is arbitrary and
the complex inner product is linear in its second argument.

## Measurement statistics

`Transform.ofUnitary` and `Transform.ofAntiunitary` accept Mathlib's complex
linear and conjugate-linear isometric equivalences. Each transformation $S$
is real-linear. It acts on complex coefficients by $\sigma(z)=z$ or
$\sigma(z)=\bar z$, respectively. `Transform.inner_map` obtains
$\langle Sx,Sy\rangle=\sigma(\langle x,y\rangle)$ from the isometry and the
action on $iy$. Hence transition probabilities between unit vectors agree.
This is the forward direction of Wigner's theorem. The converse, constructing
a transformation from a ray-space symmetry, remains open here.

The following declarations in `Transform` apply to the [projective measurement
API](../QM/Projection.lean). They transform the state and the apparatus together.

| Physical quantity | Result | Declaration |
|---|---|---|
| Transition probability | $\lvert\langle Sx,Sy\rangle\rvert^2=\lvert\langle x,y\rangle\rvert^2$ | `transition_preserved` |
| Sharp event $P$ | $P'=SPS^{-1}$ is an orthogonal projection with $\|P'Sx\|^2=\|Px\|^2$ | `projection`, `weight` |
| State after selection | $P'Sx/\|P'Sx\|=S(Px/\|Px\|)$ for a positive-weight branch | `select` |
| Finite set of outcomes | All event weights, the mean and the variance survive real labeling | `family_weight`, `family_mean`, `family_variance` |
| Observable with labels $a_j$ | $\sum_j a_j P'_j=S(\sum_j a_j P_j)S^{-1}$ | `family_observable` |

## How the Hamiltonian determines the time orientation

The scalar action on $i$ is $\sigma(i)=\varepsilon i$, with $\varepsilon=1$
for a unitary and $\varepsilon=-1$ for an antiunitary. The real chain rule
therefore gives a solution $t\mapsto S\psi(\varepsilon t)$ of the transformed
equation. `Transform.bounded_solution` and `Transform.unbounded_solution`
implement this cancellation of signs.

For self-adjoint Hamiltonians $A$ and $B$, possibly unbounded, the precise
statement of `Transform.intertwines_iff_evolve` is

$$
\bigl(\forall x\in D(A),\ Sx\in D(B),\ BSx=SAx\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall x,t,\ SU_A(t)x=U_B(\varepsilon t)Sx\bigr).
$$

`Transform.Intertwines` records the left side through graph membership.
[Uniqueness of strong solutions](../QM/Stone.lean) proves the forward
implication on $D(A)$. Density and continuity give the identity on the
entire Hilbert space. Conversely, the derivative at zero recovers both
membership in $D(B)$ and the value of $BSx$.
`Transform.inverse_intertwines` and `Transform.domain_iff` strengthen the
inclusion to $S D(A)=D(B)$. `Transform.unitaryConj_evolve` specializes to
[Physlib's unitary conjugation of partial linear maps](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/Physlib/QuantumMechanics/Operators/UnitaryConj.lean).

## The full spectral law

The [spectral resolution](../QM/Spectral.lean) defines the finite measure
$\mu_x^A(E)=\|P_A(E)x\|^2$. It is a probability law for unit vectors.
`boundedFunction_expectation` obtains $\langle x,f(A)x\rangle=\int f\,d\mu_x^A$
for every bounded complex Borel function. Its proof uses the spectral norm
identity with $f$, $f+1$ and $f+i$ to recover both components of the expectation.
In particular, `spectral_characteristic` gives

$$
\int e^{itr}\,d\mu_x^A(r)=\langle x,U_A(-\hbar t)x\rangle.
$$

For an antiunitary the two changes, complex conjugation and the sign of
time, cancel in this characteristic function. Uniqueness of characteristic
functions gives $\mu_{Sx}^B=\mu_x^A$ for every state, even if its second
energy moment diverges. `Transform.diagonalMeasure` and `Transform.energyLaw`
record the finite-measure and normalized versions. Polarization then gives

$$
S f(A) S^{-1}=(\sigma\circ f)(B),\qquad
S P_A(E) S^{-1}=P_B(E)
$$

in `Transform.functional_calculus` and `Transform.spectral_event` for every
bounded Borel $f$ and every Borel event $E$.

## Kramers partners and spin

If $\Theta$ is antiunitary and $\Theta^2=-1$, `kramers_orthogonal` gives
$\langle x,\Theta x\rangle=0$ for every $x$. When $\Theta$ intertwines
a Hamiltonian with itself, `kramers_partner` supplies a nonzero orthogonal
partner of each nonzero eigenvector at the same real eigenvalue. This
conclusion concerns eigenvectors. It makes no assertion about the
multiplicity of the continuous spectrum.

The spin example verifies $\Theta^2=-1$ and the reversal of all three
Pauli operators in `spin_reversal_square` and `spin_reverses_X`, `spin_reverses_Y`,
`spin_reverses_Z`. At nonzero field, `spin_reverses_field` relates two
different Hamiltonians, so the Kramers hypothesis of invariance at fixed field
does not apply. An example with $\Theta^2=+1$ is the coordinate conjugation in
[PhyslibAlpha's spinless tight-binding chain](https://github.com/leanprover-community/physlib/blob/4e76aaeaa484b64526fcd10b6ac9b8f347642c59/PhyslibAlpha/CondensedMatter/TightBindingChain/Current/TimeReversal.lean).
