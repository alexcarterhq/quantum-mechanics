module

public import PhyslibAlpha.QuantumMechanics.Hydrogen.BoundStatesL2
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of polynomial moments against a radial exponential

Fix a positive inverse length κ. For an L² vector u, the function
exp(−κ‖x‖)u(x) is integrable and all of its directional moments exist.
If these moments vanish then so does its Fourier transform. To see this,
fix a direction p and continue the moment identities along the imaginary
axis by a finite sequence of Taylor expansions of exp(it⟪x,p⟫). Each
increment δ satisfies |δ|‖p‖ < κ. The remaining exponential decay gives
an integrable bound independent of the Taylor order.

Fourier uniqueness is proved by pairing with Schwartz functions. This
argument works in every finite dimension and uses no completeness
hypothesis about hydrogenic bound states.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb

open MeasureTheory Filter QuantumMechanics PhyslibAlpha.Hydrogen Real FourierTransform
open scoped InnerProductSpace SchwartzMap Topology ContDiff

variable {d : ℕ} {κ : ℝ}

private theorem poly_direction (p : Space d) :
    IsPolyBounded (fun x : Space d => ⟪x, p⟫_ℝ) := by
  refine ⟨‖p‖, 1, norm_nonneg _, fun x => (abs_real_inner_le_norm x p).trans ?_⟩
  rw [pow_one, mul_comm ‖p‖]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg p)

/-- Square integrability of each individual real test function. -/
theorem moment_memLp (hκ : 0 < κ) (p : Space d) (n : ℕ) :
    MemLp (fun x : Space d => Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n) 2 volume := by
  have h : Continuous (fun x : Space d => Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n) := by fun_prop
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
  exact integrable_sq_of_le_mul_exp hκ h.aestronglyMeasurable ((poly_direction p).pow n)
    (fun x => by rw [abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, mul_comm])

private def term (κ : ℝ) (u : SpaceDHilbertSpace d) (p : Space d)
    (n : ℕ) (t : ℝ) (x : Space d) : ℂ :=
  Complex.exp (((t * ⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) *
    ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ) * u x

private theorem term_norm (κ : ℝ) (u : SpaceDHilbertSpace d) (p : Space d)
    (n : ℕ) (t : ℝ) (x : Space d) :
    ‖term κ u p n t x‖ = Real.exp (-κ * ‖x‖) * |⟪x, p⟫_ℝ ^ n| * ‖u x‖ := by
  rw [term, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

private theorem term_integrable (hκ : 0 < κ) (u : SpaceDHilbertSpace d) (p : Space d)
    (n : ℕ) (t : ℝ) : Integrable (term κ u p n t) := by
  have hm : AEStronglyMeasurable (term κ u p n t) volume := by
    have h : Continuous (fun x : Space d =>
        Complex.exp (((t * ⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ)) := by fun_prop
    exact h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine ((moment_memLp hκ p n).norm.integrable_mul (Lp.memLp u).norm).mono'
    hm (Eventually.of_forall fun x => ?_)
  rw [term_norm, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- All moment integrals in the density criterion are absolutely convergent. -/
theorem moment_integrable (hκ : 0 < κ) (u : SpaceDHilbertSpace d) (p : Space d) (n : ℕ) :
    Integrable (fun x : Space d =>
      ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ) * u x) := by
  simpa only [term, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    using (show Integrable (fun x => term κ u p n 0 x) from term_integrable hκ u p n 0)

private theorem exp_partial_bound (z : ℂ) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, z ^ m / (m.factorial : ℂ)‖ ≤ Real.exp ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  have hs := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  rw [Real.exp_eq_exp_ℝ, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun _ _ => by positivity)

private theorem exp_term_bound (κ t δ : ℝ) (u : SpaceDHilbertSpace d) (p : Space d)
    (n N : ℕ) (x : Space d) :
    ‖(∑ m ∈ Finset.range N, (((δ * ⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) ^ m /
        (m.factorial : ℂ)) * term κ u p n t x‖ ≤
      ‖term (κ - |δ| * ‖p‖) u p n t x‖ := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (exp_partial_bound _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, term_norm, term_norm, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  gcongr
  calc
    _ ≤ |δ| * (‖x‖ * ‖p‖) + -κ * ‖x‖ := by gcongr; exact abs_real_inner_le_norm _ _
    _ = _ := by ring

/-- One Taylor step preserves the full family of vanishing moments. -/
private theorem moment_step (hκ : 0 < κ) (u : SpaceDHilbertSpace d) (p : Space d)
    {t δ : ℝ} (hδ : |δ| * ‖p‖ < κ)
    (hz : ∀ n : ℕ, (∫ x, term κ u p n t x) = 0) (n : ℕ) :
    (∫ x, term κ u p n (t + δ) x) = 0 := by
  let z := fun x : Space d => ((δ * ⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I
  let c := fun m : ℕ => ((δ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  let F := fun (m : ℕ) (x : Space d) => c m * term κ u p (n + m) t x
  let S := fun (N : ℕ) (x : Space d) => ∑ m ∈ Finset.range N, F m x
  have hi (m : ℕ) : Integrable (F m) := (term_integrable hκ u p (n + m) t).const_mul (c m)
  have he (N : ℕ) (x : Space d) :
      S N x = (∑ m ∈ Finset.range N, z x ^ m / (m.factorial : ℂ)) * term κ u p n t x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    unfold F c term z
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_pow]
    ring
  have hs (N : ℕ) : (∫ x, S N x) = 0 := by
    unfold S
    rw [integral_finsetSum _ (fun m _ => hi m)]
    apply Finset.sum_eq_zero
    intro m _
    unfold F
    rw [integral_const_mul, hz, mul_zero]
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun N => S N x) atTop (𝓝 (term κ u p n (t + δ) x)) := by
    refine Eventually.of_forall fun x => ?_
    simp_rw [he]
    have h : HasSum (fun m : ℕ => z x ^ m / (m.factorial : ℂ)) (Complex.exp (z x)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have ht : term κ u p n (t + δ) x = Complex.exp (z x) * term κ u p n t x := by
      unfold term z
      rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [ht]
    exact h.tendsto_sum_nat.mul_const _
  have hsum : Tendsto (fun N => ∫ x, S N x) atTop (𝓝 (∫ x, term κ u p n (t + δ) x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖term (κ - |δ| * ‖p‖) u p n t x‖)
      (fun N => (integrable_finsetSum _ (fun m _ => hi m)).aestronglyMeasurable)
      (term_integrable (sub_pos.mpr hδ) u p n t).norm ?_ hlim
    intro N
    exact Eventually.of_forall fun x => by rw [he]; exact exp_term_bound κ t δ u p n N x
  simp_rw [hs] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

private theorem moments_all_times (hκ : 0 < κ) (u : SpaceDHilbertSpace d) (p : Space d)
    (h : ∀ n : ℕ, (∫ x : Space d,
      ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ) * u x) = 0)
    (t : ℝ) (n : ℕ) : (∫ x, term κ u p n t x) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| * ‖p‖ / κ)
  have hN' : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  let δ := t / N
  have hδ : |δ| * ‖p‖ < κ := by
    rw [show δ = t / N from rfl, abs_div, abs_of_pos hN', div_mul_eq_mul_div,
      div_lt_iff₀ hN', mul_comm κ]
    exact (div_lt_iff₀ hκ).mp hN
  have step (k : ℕ) : ∀ m : ℕ, (∫ x, term κ u p m (k * δ) x) = 0 := by
    induction k with
    | zero =>
      intro m
      simpa only [Nat.cast_zero, zero_mul, term, Complex.ofReal_zero,
        Complex.exp_zero, one_mul] using h m
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact moment_step hκ u p hδ ih
  have he := step N n
  rwa [show N * δ = t by unfold δ; field_simp] at he

/-- The integral Fourier transform is faithful on integrable functions.
Testing against Schwartz functions avoids any inversion assumption on f. -/
private theorem fourier_integral_unique {f : Space d → ℂ} (hi : Integrable f)
    (h : ∀ p : Space d, 𝓕 f p = 0) : f =ᵐ[volume] 0 := by
  have hp (g : 𝓢(Space d, ℂ)) : (∫ x, g x • f x) = 0 := by
    let v : 𝓢(Space d, ℂ) := 𝓕⁻ g
    have he : (∫ x, 𝓕 v x • f x) = ∫ x, v x • 𝓕 f x := by
      rw [SchwartzMap.fourier_coe]
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (V := Space d) (W := Space d) (L := innerₗ (Space d)) (f := ⇑v) (g := f)
        (μ := volume) (ν := volume)
        continuous_fourierChar continuous_inner v.integrable hi
    rw [show 𝓕 v = g from fourier_fourierInv_eq g] at he
    simpa only [h, smul_zero, integral_zero] using he
  refine ae_eq_of_integral_contDiff_smul_eq hi.locallyIntegrable
    (integrable_zero _ _ _).locallyIntegrable ?_
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using hp (hs'.toSchwartzMap hg')

/-- Completeness in arbitrary finite dimension. Directional powers alone
are sufficient. No prior regularity of the L² state is required. -/
theorem momentDensity_dimension (hκ : 0 < κ) (u : SpaceDHilbertSpace d)
    (h : ∀ (p : Space d) (n : ℕ), (∫ x : Space d,
      ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ) * u x) = 0) : u = 0 := by
  let f := fun x : Space d => (Real.exp (-κ * ‖x‖) : ℂ) * u x
  have hi : Integrable f := by
    simpa only [f, pow_zero, mul_one] using moment_integrable hκ u 0 0
  have hf (p : Space d) : 𝓕 f p = 0 := by
    rw [Real.fourier_eq']
    simpa only [term, pow_zero, mul_one, smul_eq_mul, mul_assoc, f] using
      moments_all_times hκ u p (h p) (-2 * Real.pi) 0
  apply Lp.ext
  refine (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))).symm)
  filter_upwards [fourier_integral_unique hi hf] with x hx
  have hn : (Real.exp (-κ * ‖x‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact (mul_eq_zero.mp hx).resolve_left hn

/-- The test family needed at a fixed inverse length for the Coulomb
Hamiltonian on three-dimensional space. -/
theorem momentDensity {κ : ℝ} (hκ : 0 < κ) (u : SpaceDHilbertSpace 3)
    (h : ∀ (p : Space 3) (n : ℕ), (∫ x : Space 3,
      ((Real.exp (-κ * ‖x‖) * ⟪x, p⟫_ℝ ^ n : ℝ) : ℂ) * u x) = 0) : u = 0 :=
  momentDensity_dimension hκ u h

end QM.Coulomb
