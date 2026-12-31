module

public import QM.Coulomb.Compact
public import QM.Coulomb.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The spectrum of the attractive Coulomb Hamiltonian in three dimensions

The point spectrum consists of the Balmer series with multiplicities N².
Every nonnegative real energy lies in the continuous spectrum, including
the threshold 0. Negative spectral values have closed shifted range, and
self-adjointness rules out residual and nonreal spectrum.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics

variable (H : HydrogenAtom 3) {E : ℝ}

theorem continuous_iff (hk : 0 < H.k) :
    (E : ℂ) ∈ (hamiltonian H).continuousSpectrum ↔ 0 ≤ E :=
  ⟨fun h => le_of_not_gt (fun he => negative_not_continuous H he h),
   nonnegative_continuous H hk⟩

theorem continuous_spectrum (hk : 0 < H.k) :
    (hamiltonian H).continuousSpectrum = Complex.ofReal '' Set.Ici 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨e,rfl⟩ := LinearPMap.IsSelfAdjoint.spectrum_real (closure_self_adjoint H)
      ((hamiltonian H).continuousSpectrum_subset_spectrum hz)
    exact ⟨e, (continuous_iff H hk).mp hz, rfl⟩
  · rintro ⟨e,he,rfl⟩
    exact nonnegative_continuous H hk he

/-- The full complex spectrum in the physical Hilbert space. -/
theorem full_spectrum (hk : 0 < H.k) :
    (hamiltonian H).spectrum =
      Set.range (fun n => (H.energyLevel n : ℂ)) ∪ Complex.ofReal '' Set.Ici 0 := by
  rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
    Set.union_empty, point_spectrum H hk, continuous_spectrum H hk]

theorem spectrum_iff (hk : 0 < H.k) :
    (E : ℂ) ∈ (hamiltonian H).spectrum ↔ E ∈ Set.range H.energyLevel ∨ 0 ≤ E := by
  rw [LinearPMap.IsClosed.spectrum_eq (closure_self_adjoint H).isClosed,
    LinearPMap.IsSelfAdjoint.residualSpectrum_eq_empty (closure_self_adjoint H),
    Set.union_empty, Set.mem_union, point_iff H hk, continuous_iff H hk]
  rfl

theorem negative_spectrum (hk : 0 < H.k) :
    {e : ℝ | (e : ℂ) ∈ (hamiltonian H).spectrum} ∩ Set.Iio 0 = Set.range H.energyLevel := by
  ext e
  constructor
  · rintro ⟨h,he⟩
    exact ((spectrum_iff H hk).mp h).resolve_right (not_le.mpr he)
  · rintro ⟨n,rfl⟩
    exact ⟨(spectrum_iff H hk).mpr (Or.inl ⟨n,rfl⟩), energy_negative H hk n⟩

/-- In the gap between adjacent levels the resolvent exists, including
energies which were only known to lack eigenvectors from quantization. -/
theorem gap (hk : 0 < H.k) (n : ℕ) (hl : H.energyLevel n < E)
    (hr : E < H.energyLevel (n + 1)) : (E : ℂ) ∉ (hamiltonian H).spectrum := by
  intro h
  obtain ⟨m, rfl⟩ := ((spectrum_iff H hk).mp h).resolve_right
    (not_le.mpr (hr.trans (energy_negative H hk _)))
  have hmono := (H.energyLevel_strictMono (by decide) hk.ne').monotone
  rcases le_or_gt m n with h | h
  · exact hl.not_ge (hmono h)
  · exact hr.not_ge (hmono h)

/-- Statement in terms of a positive principal number and Rydberg energy. -/
theorem rydberg_spectrum (hk : 0 < H.k) :
    (E : ℂ) ∈ (hamiltonian H).spectrum ↔
      (∃ N : ℕ, 0 < N ∧ E = -H.rydbergEnergy / (N : ℝ)^2) ∨ 0 ≤ E := by
  rw [spectrum_iff H hk]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+1, Nat.succ_pos _, by rw [energy_formula]; push_cast; rfl⟩
  · rintro ⟨_ | n, hn, rfl⟩
    · exact False.elim (Nat.not_lt_zero _ hn)
    · exact ⟨n, by rw [energy_formula]; push_cast; rfl⟩

end QM.Coulomb
