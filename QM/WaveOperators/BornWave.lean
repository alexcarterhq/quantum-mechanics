module

public import QM.WaveOperators.Localized
import Mathlib.Tactic.Ring

/-!
# Wave operators as a function of the coupling

Let `V` be a bounded square-integrable real potential and `c` a real
coupling. For states with integrable free contact `‖V U₀(t)x‖` we prove
an exact absolutely convergent integral formula for `Ω_d(cV)x - x`.
It yields a uniform finite-time comparison bound with explicit constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace

namespace QM.WaveOperators.Localizer

variable (L : Localizer) (P : Particle) (d : Direction) (c : ℝ)

local notation "H" => SpaceDHilbertSpace 3

/-- Couple the potential to a real parameter. -/
def couple (L : Localizer) (c : ℝ) : Potential :=
  ⟨fun q => c * L.potential.val q, L.potential.square.const_mul c⟩

theorem coupled_action (y : (L.couple c).op.domain) :
    (L.couple c).op y = (c : ℂ) • L.action (y : H) := by
  apply Lp.ext
  filter_upwards [multiplier_apply y, L.action_ae (y : H),
    Lp.coeFn_smul (c : ℂ) (L.action (y : H))] with q h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, h₂, smul_eq_mul]
  simp [couple, mul_assoc]

theorem action_symmetric (x y : H) :
    ⟪L.action x, y⟫_ℂ = ⟪x, L.action y⟫_ℂ :=
  (LinearPMap.IsSelfAdjoint.isSymmetric L.potential.selfAdjoint)
    ⟨x, by rw [L.domain]; trivial⟩ ⟨y, by rw [L.domain]; trivial⟩

local notation "U" => P.interacting (L.couple c)
local notation "U₀" => P.reference 3

/-- Interaction applied to the free trajectory. -/
def contact (x : H) (t : ℝ) : H := L.action ((U₀).U (d.time t) x)

/-- Sufficient state conditions for the coupling expansion. -/
structure Probe (x : H) : Prop where
  domain : x ∈ (P.free 3).domain
  finite : ∀ e : Direction, IntegrableOn (fun t => ‖L.contact P e x t‖) (Ioi 0)

theorem packet_probe {ρ : ℝ} (hρ : 0 < ρ) (p : Space 3) :
    L.Probe P (Gaussian.packet hρ p) :=
  ⟨Gaussian.packet_mem_free hρ P p, fun e => L.localized_packet P e hρ p⟩

theorem contact_continuous (x : H) : Continuous (L.contact P d x) :=
  L.action.continuous.comp (((U₀).group.continuous x).comp d.continuous)

/-- The time-integrated free contact, scaled by `1/ℏ`. -/
def cost (x : H) : ℝ := 1 / P.h.val * ∫ t in Ioi (0 : ℝ), ‖L.contact P d x t‖

theorem cost_nonneg (x : H) : 0 ≤ L.cost P d x :=
  mul_nonneg (one_div_pos.mpr P.h.2).le (integral_nonneg fun _ => norm_nonneg _)

/-- The sign is positive in the outgoing and negative in the incoming
comparison derivative. -/
def coefficient (P : Particle) (d : Direction) : ℂ :=
  (d.time 1 : ℂ) * (Complex.I / (P.h.val : ℂ))

theorem coefficient_norm : ‖coefficient P d‖ = 1 / P.h.val := by
  rw [coefficient, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    d.abs_time, abs_one, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.h.2]

def comparisonDerivative (x : H) (t : ℝ) : H :=
  ((c : ℂ) * coefficient P d) • (U).U (-(d.time t)) (L.contact P d x t)

theorem comparisonDerivative_continuous (x : H) : Continuous (L.comparisonDerivative P d c x) :=
  ((U).action_continuous d.continuous.neg (L.contact_continuous P d x)).const_smul
    ((c : ℂ) * coefficient P d)

theorem comparisonDerivative_norm (x : H) (t : ℝ) :
    ‖L.comparisonDerivative P d c x t‖ =
      (|c| * (1 / P.h.val)) * ‖L.contact P d x t‖ := by
  rw [comparisonDerivative, norm_smul, Dynamics.norm, norm_mul, coefficient_norm,
    Complex.norm_real, Real.norm_eq_abs]

variable {x : H}

theorem comparisonDerivative_integrable (hx : L.Probe P x) :
    IntegrableOn (L.comparisonDerivative P d c x) (Ioi 0) :=
  ((hx.finite d).const_mul (|c| * (1 / P.h.val))).mono'
    (L.comparisonDerivative_continuous P d c x).aestronglyMeasurable
    (Eventually.of_forall fun t => (L.comparisonDerivative_norm P d c x t).le)

theorem comparison_derivative (hx : L.Probe P x) (t : ℝ) :
    HasDerivAt (fun s => comparison U U₀ (d.time s) x) (L.comparisonDerivative P d c x t) t := by
  let y : (P.free 3).domain := ⟨x, hx.domain⟩
  have hf := Spectral.preserves_domain (P.free 3) (P.free_selfAdjoint 3) P.h y (d.time t)
  have hm : Spectral.evolve (P.free 3) (P.free_selfAdjoint 3) P.h (d.time t) y ∈
      (P.total (L.couple c)).domain := by rw [P.total_domain]; exact hf
  have hd := (compareAt_derivative P.h (P.total_selfAdjoint (L.couple c))
    (P.free_selfAdjoint 3) y (d.time t) hm).scomp t (d.derivative t)
  have he : P.total (L.couple c) ⟨_, hm⟩ - P.free 3 ⟨_, hf⟩ =
      (c : ℂ) • L.contact P d x t := by
    change P.free 3 ⟨_, hf⟩ + (L.couple c).op ⟨_, hm.2⟩ - P.free 3 ⟨_, hf⟩ = _
    rw [add_sub_cancel_left]
    exact L.coupled_action c _
  rw [he, map_smul] at hd
  rw [comparisonDerivative, coefficient, mul_comm (c : ℂ), mul_smul, mul_smul, Complex.coe_smul]
  exact hd

theorem comparison_at_zero : comparison U U₀ (d.time 0) x = x := by
  rw [d.time_zero, comparison_apply, neg_zero, Dynamics.zero, Dynamics.zero]

/-- Exact absolutely convergent formula at arbitrary coupling. -/
theorem wave_integral (hx : L.Probe P x) :
    (P.wave (L.couple c) d).W x - x =
      ∫ t in Ioi (0 : ℝ), L.comparisonDerivative P d c x t := by
  have hf := path_continuous P.h (P.total_selfAdjoint (L.couple c))
    (P.free_selfAdjoint 3) d x
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto (hf.continuousWithinAt (x := 0))
    (fun t _ => L.comparison_derivative P d c hx t)
    (L.comparisonDerivative_integrable P d c hx) ((P.wave (L.couple c) d).converges x)
  change _ = _ - comparison U U₀ (d.time 0) x at hi
  rw [L.comparison_at_zero] at hi
  exact hi.symm

theorem integral_norm_comparisonDerivative (x : H) :
    (∫ t in Ioi (0 : ℝ), ‖L.comparisonDerivative P d c x t‖) = |c| * L.cost P d x := by
  simp only [L.comparisonDerivative_norm, integral_const_mul, cost, mul_assoc]

theorem wave_difference (hx : L.Probe P x) :
    ‖(P.wave (L.couple c) d).W x - x‖ ≤ |c| * L.cost P d x := by
  rw [L.wave_integral P d c hx, ← L.integral_norm_comparisonDerivative]
  exact norm_integral_le_integral_norm _

/-- A finite-time perturbation estimate uniform on the chosen half-line. -/
theorem orbit_difference (hx : L.Probe P x) {t : ℝ} (ht : 0 ≤ t) :
    ‖(U).U (d.time t) x - (U₀).U (d.time t) x‖ ≤ |c| * L.cost P d x := by
  have hi := (L.comparisonDerivative_continuous P d c x).intervalIntegrable (μ := volume) 0 t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => L.comparison_derivative P d c hx s) hi
  rw [L.comparison_at_zero, intervalIntegral.integral_of_le ht] at he
  rw [norm_sub_rev, ← dist_eq_norm, ← (U).dist_map (-(d.time t)), Dynamics.cancel,
    dist_eq_norm, ← comparison_apply, ← he, ← L.integral_norm_comparisonDerivative]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (L.comparisonDerivative_integrable P d c hx).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h))

end QM.WaveOperators.Localizer
