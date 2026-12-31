module

public import QM.WaveOperators.PartialWave
public import QM.WaveOperators.FreeSupport
import Mathlib.Tactic.Ring

/-!
# The continuum measure in a single angular channel

A nonzero Sturmian has an exponential envelope in position space.
As a free initial state it therefore sees every positive-energy set
of positive Lebesgue measure. The wave operator transports this
dominating measure to the same angular channel of the Coulomb problem.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen QM.Coulomb
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard.PartialWave

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)

private theorem exponential_integrable {c : ℝ} (hc : 0 < c) {g : Space 3 → ℝ}
    (hg : Continuous g) (hb : IsPolyBounded g) :
    Integrable (fun q => |g q| * Real.exp (-(c * ‖q‖))) := by
  have hs {f : Space 3 → ℝ} (hf : Continuous f) (hp : IsPolyBounded f) :
      MemLp (fun q => |f q| * Real.exp (-(c/2 * ‖q‖))) 2 volume := by
    have hm : Continuous (fun q => |f q| * Real.exp (-(c/2 * ‖q‖))) := by fun_prop
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact integrable_sq_of_le_mul_exp (half_pos hc) hm.aestronglyMeasurable hp
      (fun q => (abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).le)
  refine ((hs hg hb).integrable_mul (hs continuous_const (IsPolyBounded.const 1))).congr ?_
  filter_upwards with q
  rw [Pi.mul_apply, abs_one, one_mul, mul_assoc, ← Real.exp_add]
  ring_nf

private theorem envelope_of_poly {g : Space 3 → ℝ} (hg : Continuous g) (hb : IsPolyBounded g) :
    ExponentialEnvelope (fun q => ((g q * Real.exp (-(κ A * ‖q‖)) : ℝ) : ℂ)) (κ A / 2) := by
  have hc := half_pos (κ_pos A)
  have he (q : Space 3) : Real.exp (κ A / 2 * ‖q‖) *
      ‖((g q * Real.exp (-(κ A * ‖q‖)) : ℝ) : ℂ)‖ =
        |g q| * Real.exp (-(κ A / 2 * ‖q‖)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_left_comm, ← Real.exp_add]
    ring_nf
  refine ⟨hc, Continuous.aestronglyMeasurable (by fun_prop), ?_, ?_⟩
  · simp only [he]
    exact exponential_integrable hc hg hb
  · simp only [he]
    have hi := exponential_integrable hc (continuous_norm.mul hg) (IsPolyBounded.norm.mul hb)
    simpa only [Pi.mul_apply, abs_mul, abs_of_nonneg (norm_nonneg _), mul_assoc] using hi

theorem orbital_envelope (n : ℕ) :
    ExponentialEnvelope (fun q => (shape A P n q : ℂ)) (κ A / 2) := by
  let g := fun q : Space 3 =>
    (laguerreScaled (κ A) n (2*l+3-2)).eval ‖q‖ * toFun P.val q
  have hp : Continuous (toFun P.val) := (contDiff_toFun_infty P.val).continuous
  have hc : Continuous g := by unfold g; fun_prop
  have hg : IsPolyBounded g :=
    (IsPolyBounded.norm.polynomial_eval _).mul (IsPolyBounded.toFun P.val)
  have he : shape A P n = (fun q => g q * Real.exp (-(κ A * ‖q‖))) := by
    funext q
    unfold shape radialFactor g
    ring
  rw [he]
  exact envelope_of_poly A hc hg

theorem dominates (d : Direction) (n : ℕ) (hn : orbital A P n ≠ 0) :
    (volume : Measure ℝ).restrict (Ici 0) ≪ energyMeasure A (wave A d (orbital A P n)) := by
  rw [energyMeasure, diagonalMeasure]
  exact (particle A).free_dominates (orbital_envelope A P n) _ (orbital_ae A P n) hn

theorem continuum_dominated (d : Direction) (n : ℕ) (hn : orbital A P n ≠ 0) (x : H) :
    energyMeasure A (continuumFilter A x) ≪ energyMeasure A (wave A d (orbital A P n)) := by
  refine Measure.AbsolutelyContinuous.trans ?_ (dominates A P d n hn)
  rw [energyMeasure, continuumFilter, energyFilter, Spectral.diagonal_event _ _ measurableSet_Ici]
  have h := (continuum_ac A x).restrict (Ici 0)
  rw [Measure.restrict_restrict measurableSet_Ici, inter_self] at h
  exact h

end QM.WaveOperators.Dollard.PartialWave
