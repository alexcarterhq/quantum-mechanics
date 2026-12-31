module

public import QM.Hubbard.Correlations
public import QM.Hubbard.DimerTolerance
public import QM.Hubbard.DimerVariational
public import QM.Hubbard.DimerLimit

/-!
# The finite-site spinful Hubbard model

The real-space interaction measures double occupation. Its normal
ordering and the general spin-independent two-body Hamiltonian are
derived on the actual finite CAR Fock space. The theory includes
spin and pseudospin commutators, normalized η-pairing states, local
occupation statistics and exact off-diagonal pair correlations.
The two-site example gives the ground state, exchange splitting,
uniform spin limit, leakage-free gates and a CAR realization of CHSH
with a quantitative tolerance for preparation and detector errors.
See `docs/Hubbard.md`.
-/
