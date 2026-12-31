module

public import QM.Coulomb.MinMax
public import QM.Spectral.MaxMin

/-!
# Hydrogen eigenvalues by orthogonality constraints

For each variational index k remove the lower eigenspaces. This
realizes the largest possible lower bound with fewer than k constraints.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics

variable (H : HydrogenAtom 3)

theorem constrained_lower (hk : 0 < H.k) (n : ℕ)
    (x : (hamiltonian H).domain) (hx : x.val ∈ (lowerSpace H n)ᗮ) (hn : ‖x.val‖ = 1) :
    H.energyLevel n ≤ mean H x := by
  apply Spectral.le_mean_of_event_zero _ (closure_self_adjoint H) x hn
  apply (Spectral.orthogonal_band _ (closure_self_adjoint H) _ x).mp
  unfold lowerSpace at hx
  rw [partialBound_lt H hk] at hx
  exact hx

theorem maxmin (hk : 0 < H.k) (n k : ℕ)
    (hlo : orbitalCount n < k) (hhi : k ≤ orbitalCount (n+1)) :
    IsGreatest (Spectral.complementaryBounds (hamiltonian H) k) (H.energyLevel n) := by
  constructor
  · exact ⟨lowerSpace H n, lowerSpace_finite H hk n, (lowerSpace_count H hk n).trans_lt hlo,
      constrained_lower H hk n⟩
  · exact fun _ ha => Spectral.weak_duality _ ha (minmax H hk n k hlo hhi).1

end QM.Coulomb
