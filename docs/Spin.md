# A single spin in a transverse field

Start with spin up along $z$. After a quarter turn about $x$, a direct $+y$ test
has probability zero in the convention below. If we first measure $z$ and
select the negative outcome, the next $+y$ test has probability $1/2$.
The difference comes from the state change caused by the intermediate measurement.

The declarations below live in [`QM.Spin`](../QM/Spin.lean).

## Model and conventions

Use the ordered basis $(|+z\rangle,|-z\rangle)$ of $\mathbb C^2$.
The Pauli operators satisfy $X^2=Y^2=Z^2=I$ and $XY=iZ$.
The sign convention is fixed by $Y_{01}=-i$ and $Y_{10}=i$.
For $\hbar>0$ and any real angular frequency $\omega$, set

$$
H=\frac{\hbar\omega}{2}X,\qquad
\psi(t)=
\begin{pmatrix}
\cos(\omega t/2)\\
-i\sin(\omega t/2)
\end{pmatrix}.
$$

Theorems `psi_zero`, `norm_psi` and `hasDerivAt_psi` establish the initial
condition, normalization and Schrödinger equation $i\hbar\psi'(t)=H\psi(t)$.
The time variable is real. The spinor changes sign at $2\pi$ and returns
to its initial value at $4\pi$, as shown by `psi_full_turn` and `psi_two_turns`.
Theorem `prob_phase` shows why an overall phase leaves each probability unchanged.

## Two experiments

The Born rule assigns weight $\lVert P\psi\rVert^2$ to an orthogonal projection $P$
on a normalized state. The tests here use $P_{-z}=(I-Z)/2$ and $P_{+y}=(I+Y)/2$.
Theorems `isStarProjection_zMinus` and `isStarProjection_yPlus` prove the
projection laws. The fixed-vector equivalences `zMinus_fixed_iff` and
`yPlus_fixed_iff` identify the corresponding eigenspaces.

**Alternative measurements.** On independently prepared copies of $\psi(t)$,
`prob_zMinus_psi` and `prob_yPlus_psi` give

$$
p(-z)=\sin^2(\omega t/2),\qquad
p(+y)=\frac{1-\sin(\omega t)}{2}.
$$

| Signed angle | $p(-z)$ | $p(+y)$ | Exact check |
|---|---:|---:|---|
| $0$ | $0$ | $1/2$ | `initial_outcomes` at $t=0$ |
| $\pi/2$ | $1/2$ | $0$ | `quarter_turn` |
| $-\pi/2$ | $1/2$ | $1$ | `reverse_quarter_turn` |
| $\pi$ | $1$ | $1/2$ | `half_turn` |

**Sequential measurements.** The ideal selective Lüders update prepares
$P\psi/\lVert P\psi\rVert$ on the selected branch. The definition `postSelect`
requires evidence that this branch has positive weight. Theorems
`norm_postSelect`, `prob_conditional` and `prob_repeat` prove normalization,
the conditional probability formula and immediate repeatability.

With no intervening time evolution, `joint_zMinus_yPlus` gives
$p(-z \text{ then } +y)=p(-z)/2$. This joint weight is defined even when
$p(-z)=0$. When $p(-z)>0$, `prob_yPlus_after_zMinus` gives
$p(+y\mid-z)=1/2$. At $\omega t=\pi/2$, `quarter_turn_sequential` verifies a
joint probability of $1/4$ and a conditional probability of $1/2$.

The Born rule and the ideal selective update are physical postulates.
The Lean statements derive their predictions for the specified model.

## Rotations about any axis

[`QM.Spin.Rotation`](../QM/Spin/Rotation.lean) works with a self-adjoint
operator $A$ satisfying $A^2=I$ on a complex Hilbert space. Define

$$
U_A(\theta)=\cos(\theta/2)I-i\sin(\theta/2)A.
$$

Theorems `rotation_add`, `rotation_mem_unitary` and `hasDerivAt_rotation_apply`
show that this forms a unitary group and that $U_A(\omega t)v$ solves the
Schrödinger equation for $H=\hbar\omega A/2$ with any initial vector $v$.

For a unit direction $(x,y,z)$, `axis_eq` identifies $A=xX+yY+zZ$ and
`axis_sq` verifies $A^2=I$. For spin prepared along $+z$, the two direct
probabilities at angle $\theta$ become

$$
\begin{aligned}
p(-z)&=(1-z^2)\sin^2(\theta/2),\\
p(+y)&=\frac{1-x\sin\theta+yz(1-\cos\theta)}{2}.
\end{aligned}
$$

These are `prob_zMinus_rotation` and `prob_yPlus_rotation`. With an axis
parallel to the preparation direction, the spin flip probability vanishes.
With the axis along $+x$, `rotation_x_initial` recovers the explicit spinor above.

## Reference conventions

QuadriviumPress, *Quantum Mechanics — A Spins-First, Experimental Approach*,
[Chapter 3, Pauli matrices](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L83-L100)
and [projective update](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L313-L349),
uses the same matrix conventions.
[Section 4.5](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L539-L565)
describes a general rotation in the opposite frequency convention.
[Example 4.5](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-04-time-evolution.md#L574-L592)
uses $H=-\hbar\omega X/2$. Substituting $-\omega$ into our formula recovers
its positive imaginary lower amplitude. The conversion is explicit in
`hamiltonian_reverse`, `psi_reverse` and `reverse_probabilities`.
The direct $+y$ test distinguishes the two signs. The $-z$ test alone cannot.
