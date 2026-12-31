module

public import QM.Coulomb.Counting
public import QM.Spectral.Gap

/-!
# How sharply does a trial state determine the hydrogen energy?

All trial states here are normalized and belong to the Hamiltonian domain.
No assumption is made that they are entirely in the bound sector.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

theorem spectrum_split (hk : 0 < H.k) (n : ℕ) (r : ℝ)
    (hr : (r : ℂ) ∈ (hamiltonian H).spectrum) :
    r ≤ H.energyLevel n ∨ H.energyLevel (n+1) ≤ r :=
  or_iff_not_imp_left.mpr fun h =>
    le_of_not_gt fun h' => gap H hk n (lt_of_not_ge h) h' hr

theorem first_level_split (hk : 0 < H.k) (r : ℝ)
    (hr : (r : ℂ) ∈ (hamiltonian H).spectrum) :
    r = H.energyLevel 0 ∨ H.energyLevel 1 ≤ r := by
  have hlo : H.energyLevel 0 ≤ r := by
    rw [energy_zero_level]
    exact (ground_spectrum H hk).2 hr
  exact (spectrum_split H hk 0 r hr).imp_left fun h => h.antisymm hlo

theorem first_gap_rydberg :
    H.energyLevel 1 - H.energyLevel 0 = 3 * H.rydbergEnergy / 4 := by
  rw [energy_formula, energy_zero_level]
  norm_num
  ring

/-- Expected energy, used for unit vectors. -/
abbrev mean := Spectral.meanEnergy (hamiltonian H)

abbrev spreadSq := Spectral.varianceEnergy (hamiltonian H)

variable (x : (hamiltonian H).domain)

theorem level_variance (hk : 0 < H.k) (hx : ‖x.val‖ = 1) (n : ℕ) :
    (mean H x - H.energyLevel n) * (H.energyLevel (n+1) - mean H x) ≤ spreadSq H x :=
  Spectral.gap_variance _ (closure_self_adjoint H) x hx
    ((H.energyLevel_strictMono (by decide) hk.ne') (Nat.lt_succ_self n)).le
    (spectrum_split H hk n)

theorem level_variance_eq (hk : 0 < H.k) (hx : ‖x.val‖ = 1) (n : ℕ) :
    (mean H x - H.energyLevel n) * (H.energyLevel (n+1) - mean H x) = spreadSq H x ↔
      energyFilter H {H.energyLevel n,H.energyLevel (n+1)} x = x.val :=
  Spectral.gap_variance_eq_iff _ (closure_self_adjoint H) x hx
    ((H.energyLevel_strictMono (by decide) hk.ne') (Nat.lt_succ_self n)).le
    (spectrum_split H hk n)

theorem ground_error (hk : 0 < H.k) (hx : ‖x.val‖ = 1) :
    (3 * H.rydbergEnergy / 4) * (1 - ‖levelFilter H 0 x‖ ^ 2) ≤
      mean H x + H.rydbergEnergy := by
  have h := Spectral.ground_weight _ (closure_self_adjoint H) x hx (first_level_split H hk)
  rw [first_gap_rydberg] at h
  simpa only [levelFilter, energyFilter, energy_zero_level, sub_neg_eq_add] using h

theorem ground_proximity (hk : 0 < H.k) (hx : ‖x.val‖ = 1) :
    (3 * H.rydbergEnergy / 4) * ‖x.val - levelFilter H 0 x‖ ^ 2 ≤
      mean H x + H.rydbergEnergy := by
  have h := Spectral.ground_distance _ (closure_self_adjoint H) x hx (first_level_split H hk)
  rw [first_gap_rydberg] at h
  simpa only [levelFilter, energyFilter, energy_zero_level, sub_neg_eq_add] using h

/-- A zero variational error certifies exact membership in the ground eigenspace. -/
theorem ground_iff (hk : 0 < H.k) (hx : ‖x.val‖ = 1) :
    mean H x = -H.rydbergEnergy ↔ x.val ∈ eigenspace H (-H.rydbergEnergy) := by
  constructor
  · intro hm
    have he := ground_proximity H x hk hx
    rw [hm, neg_add_cancel] at he
    have hp : 0 < 3 * H.rydbergEnergy / 4 := by
      have := H.rydbergEnergy_pos hk.ne'
      positivity
    have hz := nonpos_of_mul_nonpos_right he hp
    have hh := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
    rw [← energy_zero_level, ← level_range]
    exact ⟨x.val,(sub_eq_zero.mp hh).symm⟩
  · intro hm
    obtain ⟨_,he⟩ := mem_eigenspace_iff H |>.mp hm
    unfold mean Spectral.meanEnergy
    rw [show hamiltonian H x = ((-H.rydbergEnergy : ℝ) : ℂ) • x.val from he,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp

theorem temple_bounds (hk : 0 < H.k) (hx : ‖x.val‖ = 1) (hm : mean H x < H.energyLevel 1) :
    mean H x - spreadSq H x / (H.energyLevel 1 - mean H x) ≤ -H.rydbergEnergy ∧
      -H.rydbergEnergy ≤ mean H x := by
  constructor
  · rw [← energy_zero_level]
    exact Spectral.temple _ (closure_self_adjoint H) x hx
      ((H.energyLevel_strictMono (by decide) hk.ne') (Nat.lt_succ_self 0)).le
      (spectrum_split H hk 0) hm
  · simpa only [mean, Spectral.meanEnergy, hx, one_pow, mul_one] using lower_bound H hk x

end QM.Coulomb
