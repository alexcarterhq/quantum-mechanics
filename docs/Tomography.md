# Three-setting spin tomography

Measure the positive outputs of three Stern–Gerlach analyzers oriented along
$X,Y,Z$. Use identically prepared copies for the different settings. Given
the three exact probabilities $p=(p_x,p_y,p_z)$, define

$$
r=(2p_x-1,\,2p_y-1,\,2p_z-1),\qquad
\rho(p)=\frac12
\begin{pmatrix}
1+r_z&r_x-i r_y\\
r_x+i r_y&1-r_z
\end{pmatrix}.
$$

The test $\|r\|^2\leq1$ is necessary and sufficient for a physical state.
If it passes, the matrix is unique. Equality holds exactly for pure states.

Import [`QM.Tomography`](../QM/Tomography.lean). The definitions `centered`
and `reconstruct` implement the two formulas. All names below are relative
to `QM.Tomography`.

## What the three settings determine

| Result | Lean declaration |
|---|---|
| The matrix is positive semidefinite exactly on the closed Bloch ball | `density_posSemidef_iff` |
| The three probabilities have a unique density matrix exactly when the ball condition holds | `mixed_data_iff` |
| A unit ket realizes the data exactly on the sphere | `pure_data_iff` |
| Two unit kets give identical data iff one is a unit-modulus multiple of the other | `measurements_eq_iff` |
| At any unit direction $n$, the positive probability is $(1+n\cdot r)/2$ | `born_eq`, `stern_gerlach` |
| The purity is $\operatorname{Tr}(\rho^2)=(1+\|r\|^2)/2$ | `purity_density`, `pure_iff_purity` |

`IsDensity` uses Mathlib's `Matrix.PosSemidef` and trace one. The matrix is
Hermitian by construction. Its determinant is $(1-\|r\|^2)/4$. Necessity
follows from nonnegativity of the determinant. For sufficiency, the
identity $\rho=\rho^\dagger\rho+\det(\rho)I$ expresses it as a sum of two
positive semidefinite matrices. At determinant zero, `ket_from_column`
constructs a representative ket by dividing column $j$ by
$\sqrt{\rho_{jj}}$ for a positive diagonal entry. Trace one guarantees
such a choice, including at either pole.

The analyzer projects onto the positive eigenspace of $n\cdot\sigma$ by
`analyzer_projection` and `analyzer_fixed_iff`. Reversing the direction
exchanges the outputs by `analyzer_complete` and `born_complement`.
For a ket $v$, `born_ket`
equates the trace rule with the squared norm of the projected vector in
[`QM.Spin`](../QM/Spin.lean). In that module's transverse-field convention,
`precession_bloch` gives $(0,-\sin(\omega t),\cos(\omega t))$. Reversing
the rotation changes the sign of the $Y$ coordinate.

## Finite samples

Measured relative frequencies can fall outside the physical ball. Linear
inversion still gives a Hermitian trace-one matrix. `reconstruction_error`
quantifies its sensitivity for any two triples,

$$
\|\rho(p)-\rho(q)\|_{\mathrm{HS}}^2
=2\sum_{j=x,y,z}(p_j-q_j)^2.
$$

`bestFit` keeps a physical vector unchanged and replaces an exterior $r$
with $r/\|r\|$. `least_squares_unique` proves uniqueness for the sum of
squared discrepancies in the three positive-output frequencies, with equal
weights. `fit_bound` shows that the fitted frequencies are at least as
close to the true probabilities as the raw frequencies for every physical
state. These are deterministic estimates. A sampling distribution,
confidence level and calibration model would require additional hypotheses.

## Exact examples

In the textbook's Example 3.6, frequencies $(4/5,1/10,1/2)$ yield
$r=(3/5,-4/5,0)$. The theorem `example_tomography` verifies both unit norm
and the three projector probabilities for the representative

$$
|\psi\rangle=\sqrt{1/2}\left(|+z\rangle+\frac{3-4i}{5}|-z\rangle\right).
$$

`example_mixed` checks that $(1/2,1/2,3/4)$ gives a physical state of
purity $5/8$. Each entry of $(1,1,1)$ is a valid probability, but the
three cannot hold simultaneously. `three_certain_impossible`
rules this out and `fit_three_certain` gives the nearest Bloch vector
$(1,1,1)/\sqrt3$ for the equal-weight objective.

## Sources

* QuadriviumPress, *Quantum Mechanics*, Chapter 3, on
  [separate subensembles](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L417-L442),
  [directional probabilities](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L666-L686),
  and [density matrices and Example 3.6](https://github.com/QuadriviumPress/quantumMechanics/blob/deed3d255b2cc198cb289e6a712e4e06a75a33b5/chapters/ch-03-operators-measurement.md#L930-L986).
* Daniel A. Lidar, *Lecture Notes on the Theory of Open Quantum Systems*,
  [arXiv:1902.00967](https://arxiv.org/abs/1902.00967), on
  [the Bloch matrix, positivity and purity](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1902.00967/ToOQS_lectures.tex#L998-L1028).
