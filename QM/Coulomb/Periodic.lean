module

public import QM.Coulomb.MinMax
public import QM.Spectral.Periodic

/-!
# Exactly periodic hydrogen states

For a positive Coulomb coupling, a nonzero-time return, even up to an
overall phase, occurs exactly for superpositions supported on finitely
many bound levels. An arbitrarily close return is strictly weaker.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics Constants MeasureTheory

variable (H : HydrogenAtom 3)

theorem finite_of_return (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) {t : ℝ} (ht : t ≠ 0)
    {z : ℂ} (he : propagator H t x = z • x) : ∃ N : ℕ, partialBound H N x = x := by
  let S := {E : ℝ | Spectral.phase ℏ E t = z}
  have hc : S.Countable := Spectral.phase_fibre_countable ℏ ht z
  have hz := continuum_countable_zero H hk x (hc.mono (Set.inter_subset_left (t := Set.Ici 0)))
    Set.inter_subset_right
  have ha : ∀ᵐ E ∂energyMeasure H x, E ∈ S :=
    (Spectral.return_iff _ (closure_self_adjoint H) ℏ x t z).mp he
  have hl : ∀ᵐ E ∂energyMeasure H x, E < 0 := by
    filter_upwards [ha,measure_eq_zero_iff_ae_notMem.mp hz] with E he hn
    exact lt_of_not_ge fun h => hn ⟨he,h⟩
  let F := S ∩ Set.Icc (-H.rydbergEnergy) 0
  have hf : F.Finite := Spectral.phase_fibre_finite ℏ ht z _ _
  have hi := (H.energyLevel_strictMono (by decide) hk.ne').injective
  obtain ⟨N,hN⟩ := (hf.preimage (Set.injOn_of_injective hi)).bddAbove
  refine ⟨N+1, ?_⟩
  rw [partialBound_event H hk]
  apply (Spectral.event_fixed_iff _ (closure_self_adjoint H) (lowerLevels_measurable H _) x).mpr
  filter_upwards [ha,hl,bound_ae H hk x,Spectral.ae_spectrum _ (closure_self_adjoint H) x]
    with E he hneg hlev hs
  have heF : E ∈ F := ⟨he,(ground_spectrum H hk).2 hs,hneg.le⟩
  obtain ⟨n,rfl⟩ := (show E ∈ Set.range H.energyLevel from hlev.mp hneg)
  exact (mem_lowerLevels H).mpr ⟨n,Nat.lt_succ_of_le (hN heF),rfl⟩

theorem vector_periodic_iff (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    (∃ t : ℝ, 0 < t ∧ propagator H t x = x) ↔ ∃ N : ℕ, partialBound H N x = x := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact finite_of_return H hk x ht.ne' (z := 1) (by rw [one_smul,h])
  · rintro ⟨N,hN⟩
    exact ⟨returnTime H N,returnTime_pos H hk N,by
      simpa only [hN] using partialBound_return H hk N x⟩

/-- Allowing a common phase does not increase the set of periodic states. -/
theorem ray_periodic_iff (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) :
    (∃ t : ℝ, t ≠ 0 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ propagator H t x = z • x) ↔
    (∃ N : ℕ, partialBound H N x = x) := by
  constructor
  · rintro ⟨t,ht,z,_,h⟩
    exact finite_of_return H hk x ht h
  · intro h
    obtain ⟨t,ht,he⟩ := (vector_periodic_iff H hk x).mpr h
    exact ⟨t,ht.ne',1,norm_one,by rw [one_smul,he]⟩

theorem periodic_is_bound (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) {t : ℝ} (ht : t ≠ 0)
    {z : ℂ} (he : propagator H t x = z • x) : boundFilter H x = x := by
  obtain ⟨N,hN⟩ := finite_of_return H hk x ht he
  obtain ⟨v,hv⟩ := lowerSpace_le_bound H hk N (show x ∈ lowerSpace H N from ⟨x,hN⟩)
  change boundFilter H v = x at hv
  rw [← hv]
  exact Projective.project_twice (Spectral.event_projection _ (closure_self_adjoint H) _) v

end QM.Coulomb
