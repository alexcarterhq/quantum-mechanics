module

public import QM.Coulomb.AllCouplings
public import QM.Coulomb.Recurrence
public import QM.Spectral.WeakDecay

/-!
# What the continuum component contributes to a return experiment
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

open Set
open scoped ComplexConjugate

variable (H : HydrogenAtom 3) (x : SpaceDHilbertSpace 3)

theorem continuum_weak_decay (y : SpaceDHilbertSpace 3) :
    Tendsto (fun t => ⟪y,propagator H t (continuumFilter H x)⟫_ℂ)
      (cocompact ℝ) (𝓝 0) :=
  Spectral.event_weak_decay _ (closure_self_adjoint H) ℏ (Ici 0)
    (continuum_filter_ac H) x y

theorem repulsive_weak_decay (hk : H.k ≤ 0) (y : SpaceDHilbertSpace 3) :
    Tendsto (fun t => ⟪y,propagator H t x⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  have hi := filter_decomposition H x
  rw [repulsive_bound_zero H x hk, zero_add] at hi
  simpa only [hi] using continuum_weak_decay H x y

theorem filter_weights :
    ‖boundFilter H x‖ ^ 2 + ‖continuumFilter H x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hi : 1 - boundFilter H = continuumFilter H := by
    apply ContinuousLinearMap.ext
    intro y
    change y - boundFilter H y = continuumFilter H y
    exact sub_eq_iff_eq_add.mpr ((filter_decomposition H y).symm.trans (add_comm _ _))
  have h := Projective.weight_add_complement (Spectral.event_projection (hamiltonian H)
    (closure_self_adjoint H) (Iio 0)) x
  change Projective.weight (boundFilter H) x + Projective.weight (1 - boundFilter H) x = _ at h
  rw [hi] at h
  exact h

theorem project_orbit (s : Set ℝ) (t : ℝ) (z : ℂ) :
    energyFilter H s (propagator H t x - z • x) =
      propagator H t (energyFilter H s x) - z • energyFilter H s x := by
  rw [map_sub,map_smul]
  exact congrArg (· - z • energyFilter H s x)
    (DFunLike.congr_fun (Spectral.commute_event _ (closure_self_adjoint H) ℏ t s).eq.symm x)

def continuumAmplitude (t : ℝ) : ℂ :=
  ⟪continuumFilter H x,propagator H t (continuumFilter H x)⟫_ℂ

theorem continuum_amplitude_decay :
    Tendsto (continuumAmplitude H x) (cocompact ℝ) (𝓝 0) :=
  continuum_weak_decay H x _

/-- The total return error separates into the error in the bound subspace
and an explicit term determined by the continuum autocorrelation. -/
theorem return_error_split (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖propagator H t x - z • x‖ ^ 2 =
      ‖propagator H t (boundFilter H x) - z • boundFilter H x‖ ^ 2 +
        (2 * ‖continuumFilter H x‖ ^ 2 - 2 * (conj z * continuumAmplitude H x t).re) := by
  rw [← filter_weights H (propagator H t x - z • x)]
  simp only [boundFilter, continuumFilter, project_orbit]
  congr 1
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_smul_left, norm_smul, hz, one_mul,
    propagator, Spectral.norm_evolve, RCLike.re_eq_complex_re]
  unfold continuumAmplitude continuumFilter propagator
  ring

/-- For any choice of phase, a late return costs at least twice the
continuum weight in squared norm, up to an arbitrarily small tolerance. -/
theorem late_return_lower {a : ℝ} (ha : a < 2 * ‖continuumFilter H x‖ ^ 2) :
    ∀ᶠ t in cocompact ℝ, ∀ z : ℂ, ‖z‖ = 1 →
      a < ‖propagator H t x - z • x‖ ^ 2 := by
  have hd := ((continuum_amplitude_decay H x).norm.const_mul 2).const_sub
    (2 * ‖continuumFilter H x‖ ^ 2)
  rw [norm_zero, mul_zero, sub_zero] at hd
  filter_upwards [hd.eventually (lt_mem_nhds ha)] with t ht
  intro z hz
  have hb := Complex.re_le_norm (conj z * continuumAmplitude H x t)
  rw [norm_mul, Complex.norm_conj, hz, one_mul] at hb
  rw [return_error_split H x t hz]
  exact lt_of_lt_of_le (show a < 2 * ‖continuumFilter H x‖ ^ 2 - 2 * ‖continuumAmplitude H x t‖
    from ht) ((sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by norm_num)) _).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

end QM.Coulomb
