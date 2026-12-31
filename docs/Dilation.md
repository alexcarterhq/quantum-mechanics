# Measuring a POVM with a sharp pointer

A sharp pointer measurement on a larger Hilbert space can reproduce a
finite positive operator-valued measure, or POVM. The effects need not
commute.

Import [`QM.Dilation`](../QM/Dilation.lean). The theorem `minimal_naimark`
restricts the realization to the closed span of the measured vectors.
The theorem `physical_measurement` gives a unitary interaction and the
unnormalized output state for each outcome. Both apply to any complex
Hilbert space $H$, including infinite-dimensional and nonseparable spaces.

## What the pointer measures

Let $E_i\ge 0$ and $\sum_i E_i=I$, with finitely many outcomes. Write $A_i=\sqrt{E_i}$ for their positive square roots. On the orthogonal sum $K=\bigoplus_i H$, let $P_i$ select the $i$th coordinate. The map $Vx=(A_i x)_i$ satisfies

$$
V^\dagger P_i V=E_i,\qquad
V^\dagger V=I,\qquad
\|P_i Vx\|^2=\langle x,E_i x\rangle .
$$

[Register](../QM/Dilation/Register.lean) and [Basic](../QM/Dilation/Basic.lean) construct these operators as bounded linear maps. In the namespace `QM.Dilation`, `Observable.naimark` packages the construction. Any `Realization` satisfies `adjoint_comp`, `isometry`, `weight` and `weights_sum`.

The full sum can contain unused directions. [Minimal](../QM/Dilation/Minimal.lean) restricts any realization to $\overline{\operatorname{span}}\{P_i Vx:i,x\}$. The preparation lands there by completeness, and each projection preserves the space by orthogonality and self-adjointness. `Realization.reduced_minimal` proves that the closed span in the restricted Hilbert space is the entire space. Unitary equivalence of different minimal realizations remains outside this proof.

[Events](../QM/Dilation/Events.lean) connects Physlib's POVMs to `Observable` via `ofPOVM` on finite outcome spaces with measurable singletons. The theorem `event_compression` reconstructs the effect of every measurable set. For a Physlib measurement, `pointer_law` and `pointer_law_ket` identify that event's probability with the sum of its pointer probabilities for density operators and unit vectors respectively. [Trace](../QM/Dilation/Trace.lean) uses summable rank-one expansions to transport a trace-class input between spaces. In particular `push_dual` proves
$\operatorname{tr}(BVT V^\dagger)=\operatorname{tr}(V^\dagger BV T)$.

For QuantumInfo finite matrix POVMs, [Joint](../QM/Dilation/Joint.lean) provides `ofMatrix` and `dilated_marginals`. Given a [joint POVM](../QM/Joint.lean), row and column sums of a single sharp pointer compress to the two specified measurements. This includes the joint POVM built by `QM.Joint.product_marginals` for commuting effects.

## How the state changes

The effects determine probabilities. Implementations can have different state changes. The choice here is the square-root or generalized Lüders instrument.

Add a ready coordinate, write $Jx=(x,0)$ and $Wx=(0,Vx)$, and set
$D=J-W$. The ranges of $J$ and $W$ are orthogonal, so $D^\dagger D=2I$.
[Coupling](../QM/Dilation/Coupling.lean) proves that

$$
U=I-DD^\dagger,\qquad U^\dagger=U,\qquad U^2=I,\qquad UJ=W.
$$

The extra coordinate avoids any dimension argument about extending an isometry to a unitary. `Observable.empty_port` proves zero amplitude in the ready slot. `Observable.kraus_port` proves that a sharp test followed by reading coordinate $i$ yields $A_i$.

[Instrument](../QM/Dilation/Instrument.lean) proves the corresponding trace-class statements. The following results use the `Observable` namespace.

| Theorem | Result |
| --- | --- |
| `pointer_branch`, `implemented` | Projecting the coupled system selects a single populated coordinate carrying exactly $T\mapsto A_i T A_i$. |
| `branch_born`, `branch_zero_iff` | The branch trace equals $p_i=\operatorname{tr}(\rho E_i)$. A zero-probability branch is the zero operator. |
| `post_weighted`, `joint_rule` | For $p_i>0$, $p_i\rho_i=A_i\rho A_i$ and $p_i\Pr(B\mid i)=\operatorname{tr}(A_i B A_i\rho)$ for every subsequent effect $B$. |
| `trace_preserving`, `unread_projective` | Summing all branches preserves trace and recovers [the existing projective update](../QM/Instrument.lean) for projection-valued measurements. |

The minimal space serves the compression theorem. The implementation uses the larger register to give a concrete interaction. QuantumInfo's finite-dimensional `POVM.measurementMap` supplies a related CPTP map. This development proves the trace-class branch identities directly and makes no formal identification with that bundled map.

## Checked source passages

These references locate the physical statements. The Lean proofs supply the explicit reflection, operator-domain details and restrictions above.

- Heinosaari, Miyadera and Ziman, [An Invitation to Quantum Incompatibility](https://arxiv.org/abs/1511.07548), [joint marginals, lines 805–817](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1511.07548/quincomp.tex#L805-L817) and [compression and projected outputs, lines 1651–1663](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1511.07548/quincomp.tex#L1651-L1663). The latter sum lives on the enlarged space. Reading each coordinate gives the system output used here.
- [Understanding Quantum Instruments Through the Analysis of C*-Convexity and Their Marginals, Remark 2.25](https://arxiv.org/html/2509.11785v2#S2.Thmdfn25), indexed at `rendered/2509.11785` fragments `#S2.Thmdfn25.p1~2` and `#S2.Ex20`, gives the minimal span condition. For finite outcomes each event projection is a sum of singleton projections.
- Peres, [Classical interventions in quantum systems I](https://arxiv.org/abs/quant-ph/9906023), [lines 791–813](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/quant-ph-9906023/quant-ph-9906023-charter.tex#L791-L813), describes a sharp measurement on the system and ancilla.
- Stacey, [Von Neumann Was Not a Quantum Bayesian](https://arxiv.org/abs/1412.2409), [lines 828–851](https://github.com/psu13/arxiv-psu/blob/639173e5b21dcfd287bc2190ff1ffa38a3dcd575/1412.2409/1412.2409.tex#L828-L851) and local PDF page 16, equations (2)–(4), gives the general Kraus update. Here each outcome has one Kraus operator $A_i=\sqrt{E_i}$.

Line references identify the pinned reformatted TeX editions. Their line numbering is specific to that checkout.
