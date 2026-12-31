module

public import QM.Coulomb.Stability
public import QM.Spectral.MinMax

/-!
# The variational spectrum with the orbital degeneracies

The one-based trial-space indices C(n)+1 through C(n+1) give the same
energy, where C(n) is the sum of the first n squares. This is a sharp
min-max statement for all finite-dimensional trial spaces in the domain.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

abbrev boundSpace := (boundFilter H).toLinearMap.range

theorem bound_domain_norm (hk : 0 < H.k) (y : SpaceDHilbertSpace 3) (hy : y ∈ boundSpace H) :
    ∃ hd : y ∈ (hamiltonian H).domain, ‖hamiltonian H ⟨y,hd⟩‖ ≤ H.rydbergEnergy * ‖y‖ := by
  have hb := (Spectral.mem_band _ (closure_self_adjoint H) measurableSet_Iio y).mp hy
  have hl : ∀ᵐ e ∂energyMeasure H y, |e - 0| ≤ H.rydbergEnergy := by
    filter_upwards [hb,Spectral.ae_spectrum _ (closure_self_adjoint H) y] with e he hs
    have h : -H.rydbergEnergy ≤ e := (ground_spectrum H hk).2 hs
    rw [sub_zero, abs_of_neg (show e < 0 from he)]
    exact neg_le.mp h
  simpa using Spectral.localized_residual _ (closure_self_adjoint H) y 0 H.rydbergEnergy
    (H.rydbergEnergy_pos hk.ne').le hl

theorem bound_domain (hk : 0 < H.k) : boundSpace H ≤ (hamiltonian H).domain := by
  intro y hy
  exact (bound_domain_norm H hk y hy).choose

theorem lowerSpace_le_bound (hk : 0 < H.k) (n : ℕ) : lowerSpace H n ≤ boundSpace H := by
  unfold lowerSpace
  rw [partialBound_lt H hk]
  exact Spectral.band_mono _ (closure_self_adjoint H) measurableSet_Iio measurableSet_Iio
    (Set.Iio_subset_Iio (energy_negative H hk n).le)

theorem lowerSpace_domain (hk : 0 < H.k) (n : ℕ) :
    lowerSpace H n ≤ (hamiltonian H).domain :=
  (lowerSpace_le_bound H hk n).trans (bound_domain H hk)

/-- The counting function before level n, with internal levels numbered from zero. -/
def orbitalCount (n : ℕ) : ℕ := n * (n+1) * (2*n+1) / 6

theorem trial_bound (hk : 0 < H.k) (n : ℕ) (V : Submodule ℂ (SpaceDHilbertSpace 3))
    [FiniteDimensional ℂ V] (hd : V ≤ (hamiltonian H).domain)
    (hr : orbitalCount n < Module.finrank ℂ V) :
    ∃ x : (hamiltonian H).domain, x.val ∈ V ∧ ‖x.val‖ = 1 ∧ H.energyLevel n ≤ mean H x := by
  have hf : FiniteDimensional ℂ (Spectral.band _ (closure_self_adjoint H)
      (Set.Iio (H.energyLevel n))) := by
    change FiniteDimensional ℂ (energyFilter H (Set.Iio (H.energyLevel n))).toLinearMap.range
    rw [← partialBound_lt H hk]
    exact lowerSpace_finite H hk n
  exact Spectral.trial_lower _ (closure_self_adjoint H) (H.energyLevel n) V hd
    ((counting_function H hk n).trans_lt hr)

theorem minmax (hk : 0 < H.k) (n k : ℕ)
    (hlo : orbitalCount n < k) (hhi : k ≤ orbitalCount (n+1)) :
    IsLeast (Spectral.trialBounds (hamiltonian H) k) (H.energyLevel n) := by
  have hlo' : Spectral.band _ (closure_self_adjoint H) (Set.Iio (H.energyLevel n)) =
      lowerSpace H n := by
    unfold lowerSpace
    rw [partialBound_lt H hk]
  have hhi' : Spectral.band _ (closure_self_adjoint H) (Set.Iic (H.energyLevel n)) =
      lowerSpace H (n+1) := by
    unfold lowerSpace
    rw [partialBound_le H hk]
  have hfl : FiniteDimensional ℂ (Spectral.band _ (closure_self_adjoint H)
      (Set.Iio (H.energyLevel n))) := hlo'.symm ▸ lowerSpace_finite H hk n
  have hfu : FiniteDimensional ℂ (Spectral.band _ (closure_self_adjoint H)
      (Set.Iic (H.energyLevel n))) := hhi'.symm ▸ lowerSpace_finite H hk (n+1)
  apply Spectral.minmax _ (closure_self_adjoint H)
  · rw [hhi']
    exact lowerSpace_domain H hk _
  · rw [hlo', lowerSpace_count H hk]
    exact hlo
  · rw [hhi', lowerSpace_count H hk]
    exact hhi

end QM.Coulomb
