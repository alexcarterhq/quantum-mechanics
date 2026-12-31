module

public import QM.Dynamics
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounded perturbations

The integrals are oriented Bochner integrals, so time may have either sign.
The operator derivative and remainder estimate are in the operator norm.
The separate stationary results assume a local continuous choice of eigenvector.
-/

@[expose] public section
noncomputable section
namespace QM.Perturbation

open Bounded Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Evolution

variable (h : Hbar) (A V B : H →L[ℂ] H)

/-- Insert the perturbation at time s, evolving with B before s and A afterwards. -/
def kernel (t s : ℝ) : H →L[ℂ] H :=
  evolve h A (t - s) * generator h V * evolve h B s

theorem evolve_continuous : Continuous (evolve h A) := by
  exact continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_const (generator h A) s).continuousAt

theorem kernel_continuous (t : ℝ) : Continuous (kernel h A V B t) := by
  exact (((evolve_continuous h A).comp
    (continuous_const.sub continuous_id)).mul continuous_const).mul (evolve_continuous h B)

theorem bridge_derivative (t s : ℝ) :
    HasDerivAt (fun r => evolve h A (t - r) * evolve h B r)
      (kernel h A (B - A) B t s) s := by
  have hl : HasDerivAt (evolve h A) (evolve h A (t - s) * generator h A) (t - s) :=
    hasDerivAt_exp_smul_const (generator h A) (t - s)
  have hr : HasDerivAt (evolve h B) (generator h B * evolve h B s) s :=
    hasDerivAt_exp_smul_const' (generator h B) s
  refine ((hl.comp_const_sub t s).mul hr).congr_deriv ?_
  have hg : generator h (B - A) = generator h B - generator h A := by
    unfold generator
    rw [smul_sub]
  simp only [kernel, hg, mul_sub, sub_mul, neg_mul, mul_assoc]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

/-- Duhamel's identity. The two Hamiltonians need not commute. -/
theorem duhamel (t : ℝ) :
    evolve h B t - evolve h A t = ∫ s in (0 : ℝ)..t, kernel h A (B - A) B t s := by
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => bridge_derivative h A B t s)
    ((kernel_continuous h A (B - A) B t).intervalIntegrable 0 t)
  simpa using hd.symm

theorem norm_evolve_le_one (hA : IsSelfAdjoint A) (t : ℝ) : ‖evolve h A t‖ ≤ 1 := by
  refine (evolve h A t).opNorm_le_bound zero_le_one fun x => ?_
  rw [norm_evolve h A hA, one_mul]

omit [CompleteSpace H] in
theorem norm_generator : ‖generator h V‖ = ‖V‖ / h.val := by
  rw [generator, norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h.2]
  ring

private theorem norm_insertion (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖evolve h A t * generator h V‖ ≤ ‖V‖ / h.val := by
  rw [← norm_generator h V]
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_evolve_le_one h A hA t))

theorem norm_kernel (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t s : ℝ) :
    ‖kernel h A V B t s‖ ≤ ‖V‖ / h.val := by
  unfold kernel
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_evolve_le_one h B hB s)).trans
      (norm_insertion h A V hA _))

private theorem integral_kernel_bound (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, kernel h A V B t s‖ ≤ ‖V‖ / h.val * |t| := by
  simpa only [sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := kernel h A V B t) (fun s _ => norm_kernel h A V B hA hB t s))

/-- Stability of the full propagator in the operator norm. -/
theorem evolution_bound (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) :
    ‖evolve h B t - evolve h A t‖ ≤ ‖B - A‖ / h.val * |t| := by
  rw [duhamel]
  exact integral_kernel_bound h A (B - A) B hA hB t

theorem state_bound (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (t : ℝ) (x : H) :
    ‖evolve h B t x - evolve h A t x‖ ≤ ‖B - A‖ / h.val * |t| * ‖x‖ :=
  ((evolve h B t - evolve h A t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (evolution_bound h A B hA hB t) (norm_nonneg _))

/-- One insertion of the perturbation between unperturbed propagators. -/
def firstOrder (t : ℝ) : H →L[ℂ] H :=
  ∫ s in (0 : ℝ)..t, kernel h A V A t s

theorem firstOrder_norm_bound (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖firstOrder h A V t‖ ≤ ‖V‖ / h.val * |t| :=
  integral_kernel_bound h A V A hA hA t

omit [CompleteSpace H] in
theorem firstOrder_smul (r t : ℝ) :
    firstOrder h A (r • V) t = r • firstOrder h A V t := by
  have hg : generator h (r • V) = r • generator h V := by
    unfold generator
    rw [smul_comm]
  unfold firstOrder kernel
  simp_rw [hg, mul_smul_comm, smul_mul_assoc]
  exact intervalIntegral.integral_smul r _

theorem firstOrder_add (t : ℝ) :
    firstOrder h A (V + B) t = firstOrder h A V t + firstOrder h A B t := by
  unfold firstOrder
  rw [← intervalIntegral.integral_add ((kernel_continuous h A V A t).intervalIntegrable 0 t)
    ((kernel_continuous h A B A t).intervalIntegrable 0 t)]
  simp only [kernel, generator, smul_add, mul_add, add_mul]

/-- Integrating an error growing linearly from the origin, in either time direction. -/
theorem integral_linear_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) (C t : ℝ) (hf : ∀ s, ‖f s‖ ≤ C * |s|) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ C * (|t| ^ 2 / 2) := by
  rw [intervalIntegral.norm_intervalIntegral_eq]
  calc
    _ ≤ ∫ s in Set.uIoc 0 t, C * |s| := MeasureTheory.norm_integral_le_of_norm_le
      ((continuous_const.mul continuous_id.abs).integrableOn_uIoc) (Eventually.of_forall hf)
    _ = _ := by
      have he : (∫ s in Set.uIoc 0 t, |s|) = |t| ^ 2 / 2 := by
        simpa [one_add_one_eq_two] using (integral_pow_abs_sub_uIoc (a := 0) (b := t) 1)
      rw [MeasureTheory.integral_const_mul, he]

/-- The second-order remainder bound holds for every perturbation size. -/
theorem firstOrder_error (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) (t : ℝ) :
    ‖evolve h (A + V) t - evolve h A t - firstOrder h A V t‖ ≤
      (‖V‖ / h.val * |t|) ^ 2 / 2 := by
  rw [duhamel, add_sub_cancel_left, firstOrder,
    ← intervalIntegral.integral_sub
      ((kernel_continuous h A V (A + V) t).intervalIntegrable 0 t)
      ((kernel_continuous h A V A t).intervalIntegrable 0 t)]
  refine (integral_linear_bound _ ((‖V‖ / h.val) ^ 2) t ?_).trans (le_of_eq (by ring))
  intro s
  have hd := evolution_bound h A (A + V) hA (hA.add hV) s
  rw [add_sub_cancel_left] at hd
  rw [kernel, kernel, ← mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_insertion h A V hA _) hd
    (norm_nonneg _) (div_nonneg (norm_nonneg _) h.2.le)).trans (le_of_eq (by ring)))

theorem linear_response_error (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) (t r : ℝ) :
    ‖evolve h (A + r • V) t - evolve h A t - r • firstOrder h A V t‖ ≤
      |r| ^ 2 * ((‖V‖ / h.val * |t|) ^ 2 / 2) := by
  have he := firstOrder_error h A (r • V) hA ((IsSelfAdjoint.all r).smul hV) t
  rw [firstOrder_smul, norm_smul, Real.norm_eq_abs] at he
  exact he.trans (le_of_eq (by ring))

/-- At fixed time, differentiate the propagator with respect to the real coupling. -/
theorem linear_response (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) (t : ℝ) :
    HasDerivAt (fun r : ℝ => evolve h (A + r • V) t) (firstOrder h A V t) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let C := (‖V‖ / h.val * |t|) ^ 2 / 2
  have ht : Tendsto (fun r : ℝ => |r| * C) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.abs.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  change r ≠ 0 at hr
  rw [slope_def_module, sub_zero, zero_smul, add_zero]
  calc
    _ = ‖r⁻¹ • (evolve h (A + r • V) t - evolve h A t - r • firstOrder h A V t)‖ := by
      rw [smul_sub _ _ (r • firstOrder h A V t), inv_smul_smul₀ hr]
    _ ≤ |r|⁻¹ * (|r| ^ 2 * C) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_left (linear_response_error h A V hA hV t r)
        (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by field_simp [(abs_pos.mpr hr).ne']

end Evolution

section Transitions

variable (h : Hbar) (A V : H →L[ℂ] H) (x y : H)

/-- The coefficient of the coupling in the interaction-picture transition amplitude x → y. -/
def amplitude (t : ℝ) : ℂ :=
  ⟪evolve h A t y, firstOrder h A V t x⟫_ℂ

theorem amplitude_integral (hA : IsSelfAdjoint A) (t : ℝ) :
    amplitude h A V x y t =
      ∫ s in (0 : ℝ)..t, (-Complex.I / (h.val : ℂ)) *
        ⟪evolve h A s y, V (evolve h A s x)⟫_ℂ := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ (evolve h A t y)).comp (ContinuousLinearMap.apply ℂ H x)
  change L (∫ s in (0 : ℝ)..t, kernel h A V A t s) = _
  rw [← L.intervalIntegral_comp_comm ((kernel_continuous h A V A t).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  change ⟪evolve h A t y, evolve h A (t - s) (generator h V (evolve h A s x))⟫_ℂ = _
  have he : evolve h A t y = evolve h A (t - s) (evolve h A s y) := by
    change evolve h A t y = (evolve h A (t - s) * evolve h A s) y
    rw [← evolve_add, sub_add_cancel]
  rw [he, inner_evolve h A hA, generator, smul_apply, inner_smul_right]

private theorem norm_probability_error (z w : ℂ) (d : ℝ) (hz : ‖z‖ ≤ d) (hw : ‖w‖ ≤ d)
    (he : ‖z - w‖ ≤ d ^ 2 / 2) : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ d ^ 3 := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  calc
    _ ≤ (d + d) * (d ^ 2 / 2) :=
      mul_le_mul (add_le_add hz hw) ((abs_norm_sub_norm_le z w).trans he)
        (abs_nonneg _) (add_nonneg ((norm_nonneg z).trans hz) ((norm_nonneg w).trans hw))
    _ = d ^ 3 := by ring

omit [CompleteSpace H] in
private theorem unit_amplitude_bound {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (T : H →L[ℂ] H) : ‖⟪a, T b⟫_ℂ‖ ≤ ‖T‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [ha, one_mul]
  simpa only [hb, mul_one] using T.le_opNorm b

/-- Born probability into the freely evolved target. Orthogonality removes the
zeroth-order amplitude, so the probability error is cubic in the perturbation. -/
theorem transition_error (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪y, x⟫_ℂ = 0) (t : ℝ) :
    |‖⟪evolve h A t y, evolve h (A + V) t x⟫_ℂ‖ ^ 2 - ‖amplitude h A V x y t‖ ^ 2| ≤
      (‖V‖ / h.val * |t|) ^ 3 := by
  have hy' := (norm_evolve h A hA t y).trans hy
  have hz := (inner_evolve h A hA t y x).trans hxy
  apply norm_probability_error
  · have h₁ := (unit_amplitude_bound hy' hx _).trans
      (evolution_bound h A (A + V) hA (hA.add hV) t)
    simpa only [sub_apply, inner_sub_right, hz, sub_zero,
      add_sub_cancel_left] using h₁
  · exact (unit_amplitude_bound hy' hx _).trans (firstOrder_norm_bound h A V hA t)
  · have h₂ := (unit_amplitude_bound hy' hx _).trans (firstOrder_error h A V hA hV t)
    simpa only [sub_apply, inner_sub_right, hz, sub_zero,
      amplitude] using h₂

theorem switched_probability_error (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪y, x⟫_ℂ = 0) (t r : ℝ) :
    |‖⟪evolve h A t y, evolve h (A + r • V) t x⟫_ℂ‖ ^ 2 -
      r ^ 2 * ‖amplitude h A V x y t‖ ^ 2| ≤
      (|r| * ‖V‖ / h.val * |t|) ^ 3 := by
  have he := transition_error h A (r • V) x y hA ((IsSelfAdjoint.all r).smul hV) hx hy hxy t
  simpa only [amplitude, firstOrder_smul, smul_apply, inner_smul_right_eq_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] using he

theorem evolve_eigenstate {E : ℝ} (hx : A x = (E : ℂ) • x) (t : ℝ) :
    evolve h A t x = Complex.exp ((-Complex.I / h.val * E) * (t : ℂ)) • x := by
  let c : ℂ := -Complex.I / h.val * E
  refine evolve_eq_of_solution h A x (ψ := fun s : ℝ => Complex.exp (c * s) • x)
    ?_ (by simp) t
  intro s
  have hd : HasDerivAt (fun u : ℝ => Complex.exp (c * u))
      (Complex.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id' s).ofReal_comp.const_mul c).cexp
  refine (hd.smul_const x).congr_deriv ?_
  rw [generator, smul_apply, map_smul, hx, smul_smul, smul_smul]
  unfold c
  congr 1
  ring

/-- A constant perturbation switched on at zero gives a single beat frequency
for a pair of energy eigenstates. -/
theorem switched_amplitude (hA : IsSelfAdjoint A) {Ei Ef : ℝ}
    (hx : A x = (Ei : ℂ) • x) (hy : A y = (Ef : ℂ) • y) (t : ℝ) :
    amplitude h A V x y t = (-Complex.I / h.val * ⟪y, V x⟫_ℂ) *
      ∫ s in (0 : ℝ)..t, Complex.exp ((Complex.I / h.val * ((Ef : ℂ) - Ei)) * s) := by
  rw [amplitude_integral h A V x y hA, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [evolve_eigenstate h A y hy, evolve_eigenstate h A x hx, map_smul,
    inner_smul_left, inner_smul_right, ← Complex.exp_conj]
  simp only [map_mul, map_div₀, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _) _, ← Complex.exp_add]
  have he : (Complex.I / h.val * Ef) * (s : ℂ) +
      (-Complex.I / h.val * Ei) * (s : ℂ) =
      (Complex.I / h.val * ((Ef : ℂ) - Ei)) * s := by ring
  rw [he]
  ring

/-- Equal energies give linear growth of the first-order amplitude in time. -/
theorem switched_resonant (hA : IsSelfAdjoint A) {E : ℝ}
    (hx : A x = (E : ℂ) • x) (hy : A y = (E : ℂ) • y) (t : ℝ) :
    amplitude h A V x y t = (-Complex.I / h.val * ⟪y, V x⟫_ℂ) * t := by
  rw [switched_amplitude h A V x y hA hx hy]
  simp [intervalIntegral.integral_const, Complex.real_smul]

/-- The divided difference form is valid only away from a zero energy gap. -/
theorem switched_off_resonant (hA : IsSelfAdjoint A) {Ei Ef : ℝ}
    (hx : A x = (Ei : ℂ) • x) (hy : A y = (Ef : ℂ) • y) (hne : Ef ≠ Ei) (t : ℝ) :
    amplitude h A V x y t = ⟪y, V x⟫_ℂ *
      (1 - Complex.exp ((Complex.I / h.val * ((Ef : ℂ) - Ei)) * t)) / ((Ef : ℂ) - Ei) := by
  have hh := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hd : (Ef : ℂ) - Ei ≠ 0 := sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hne)
  have hc := mul_ne_zero (div_ne_zero Complex.I_ne_zero hh) hd
  rw [switched_amplitude h A V x y hA hx hy, integral_exp_mul_complex hc,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [Complex.I_ne_zero]
  ring

/-- One expression for the leading transition probability at every energy
gap, including degeneracy, using sinc 0 = 1. -/
theorem switched_sinc (hA : IsSelfAdjoint A) {Ei Ef : ℝ}
    (hx : A x = (Ei : ℂ) • x) (hy : A y = (Ef : ℂ) • y) (t : ℝ) :
    ‖amplitude h A V x y t‖ ^ 2 =
      ‖⟪y, V x⟫_ℂ‖ ^ 2 * (t / h.val) ^ 2 *
        Real.sinc ((Ef - Ei) / h.val * t / 2) ^ 2 := by
  by_cases hg : Ef = Ei
  · subst Ef
    rw [switched_resonant h A V x y hA hx hy]
    simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, sub_self, zero_div, zero_mul, Real.sinc_zero, div_pow, mul_pow,
      sq_abs]
    ring
  have hphase : Complex.I / h.val * ((Ef : ℂ) - Ei) * t =
      Complex.I * (((Ef - Ei) / h.val * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [switched_off_resonant h A V x y hA hx hy hg, hphase, norm_div, norm_mul,
    norm_sub_rev (1 : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, ← Complex.ofReal_sub,
    Complex.norm_real]
  simp only [Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  by_cases ht : t = 0
  · subst t
    simp
  have hh := h.2.ne'
  have hgap := sub_ne_zero.mpr hg
  have hz := div_ne_zero (mul_ne_zero (div_ne_zero hgap hh) ht) two_ne_zero
  rw [Real.sinc_of_ne_zero hz]
  field_simp

/-- An explicit bound comparing the exact probability to the sinc-squared
prediction for the constant perturbation. -/
theorem switched_sinc_error (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V)
    {Ei Ef : ℝ} (hi : A x = (Ei : ℂ) • x) (hf : A y = (Ef : ℂ) • y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪y, x⟫_ℂ = 0) (t r : ℝ) :
    |‖⟪evolve h A t y, evolve h (A + r • V) t x⟫_ℂ‖ ^ 2 -
      r ^ 2 * (‖⟪y, V x⟫_ℂ‖ ^ 2 * (t / h.val) ^ 2 *
        Real.sinc ((Ef - Ei) / h.val * t / 2) ^ 2)| ≤
      (|r| * ‖V‖ / h.val * |t|) ^ 3 := by
  rw [← switched_sinc h A V x y hA hi hf]
  exact switched_probability_error h A V x y hA hV hx hy hxy t r

end Transitions

section Stationary

variable {A : ℝ → H →L[ℂ] H} {V : H →L[ℂ] H} {E : ℝ → ℝ} {u : ℝ → H}
  {t s μ : ℝ} {x : H}

/-- The finite difference of the eigenvalue equation, projected onto an
eigenstate of the operator at the reference parameter. -/
theorem projected_difference (hA : IsSelfAdjoint (A t)) (hx : A t x = (μ : ℂ) • x)
    (hs : A s (u s) = (E s : ℂ) • u s) :
    ⟪x, (A s - A t) (u s)⟫_ℂ = ((E s : ℂ) - μ) * ⟪x, u s⟫_ℂ := by
  have hadj := ContinuousLinearMap.adjoint_inner_right (A t) x (u s)
  rw [← ContinuousLinearMap.star_eq_adjoint, hA.star_eq, hx] at hadj
  rw [sub_apply, inner_sub_right, hs, hadj, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal, sub_mul]

private theorem projected_slope (hA : IsSelfAdjoint (A t)) (hx : A t x = (μ : ℂ) • x)
    (hs : A s (u s) = (E s : ℂ) • u s) :
    ⟪x, (slope A t s) (u s)⟫_ℂ = (s - t)⁻¹ • (((E s : ℂ) - μ) * ⟪x, u s⟫_ℂ) := by
  rw [slope_def_module, smul_apply, inner_smul_right_eq_smul, projected_difference hA hx hs]

private theorem eigenspace_slope (hA : IsSelfAdjoint (A t))
    (hx : A t x = (E t : ℂ) • x) (hs : A s (u s) = (E s : ℂ) • u s) :
    ⟪x, (slope A t s) (u s)⟫_ℂ = (slope E t s : ℂ) * ⟪x, u s⟫_ℂ := by
  rw [projected_slope hA hx hs, slope_def_field, Complex.real_smul]
  push_cast
  ring

omit [CompleteSpace H] in
private theorem projection_limit (hd : HasDerivAt A V t) (hu : ContinuousAt u t) (x : H) :
    Tendsto (fun s => ⟪x, (slope A t s) (u s)⟫_ℂ) (𝓝[≠] t) (𝓝 ⟪x, V (u t)⟫_ℂ) := by
  have happ : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim : Tendsto (fun s => (slope A t s) (u s)) (𝓝[≠] t) (𝓝 (V (u t))) :=
    (happ.tendsto _).comp
      (hd.tendsto_slope.prodMk_nhds (hu.tendsto.mono_left nhdsWithin_le_nhds))
  exact tendsto_const_nhds.inner hlim

/-- Hellmann–Feynman at one parameter. The operator is differentiable in norm.
The eigenvector need only be continuous there and normalized at that point.
Existence of a local eigenpair branch is an explicit assumption. -/
theorem hellmann_feynman (hA : IsSelfAdjoint (A t)) (hd : HasDerivAt A V t)
    (hu : ContinuousAt u t) (hn : ‖u t‖ = 1)
    (he : ∀ᶠ s in 𝓝 t, A s (u s) = (E s : ℂ) • u s) :
    HasDerivAt E (⟪u t, V (u t)⟫_ℂ).re t := by
  have hnum : Tendsto (fun s => (⟪u t, (slope A t s) (u s)⟫_ℂ).re)
      (𝓝[≠] t) (𝓝 (⟪u t, V (u t)⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (projection_limit hd hu (u t))
  have hden : Tendsto (fun s => (⟪u t, u s⟫_ℂ).re) (𝓝[≠] t) (𝓝 1) := by
    have hnorm : ⟪u t, u t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
    have hc : Tendsto (fun s => ⟪u t, u s⟫_ℂ) (𝓝[≠] t) (𝓝 ⟪u t, u t⟫_ℂ) :=
      tendsto_const_nhds.inner (hu.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hnorm] at hc
    exact (Complex.continuous_re.tendsto _).comp hc
  have hlim := hnum.div hden one_ne_zero
  rw [div_one] at hlim
  refine hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hden.eventually_ne one_ne_zero] with s hs hne
  dsimp only [Pi.div_apply]
  rw [eigenspace_slope hA he.self_of_nhds hs, div_eq_iff hne]
  simp

/-- At a degeneracy the chosen limiting vector must solve the first-order
eigenvalue equation projected onto the entire degenerate eigenspace. -/
theorem degenerate_condition (hA : IsSelfAdjoint (A t)) (hd : HasDerivAt A V t)
    (hu : ContinuousAt u t) (hn : ‖u t‖ = 1)
    (he : ∀ᶠ s in 𝓝 t, A s (u s) = (E s : ℂ) • u s) (hx : A t x = (E t : ℂ) • x) :
    ⟪x, V (u t)⟫_ℂ = ((⟪u t, V (u t)⟫_ℂ).re : ℂ) * ⟪x, u t⟫_ℂ := by
  have hE := hellmann_feynman hA hd hu hn he
  have hc : Tendsto (fun s => ⟪x, u s⟫_ℂ) (𝓝[≠] t) (𝓝 ⟪x, u t⟫_ℂ) :=
    tendsto_const_nhds.inner (hu.tendsto.mono_left nhdsWithin_le_nhds)
  have he' : Tendsto (fun s => (slope E t s : ℂ)) (𝓝[≠] t) (𝓝 ((⟪u t, V (u t)⟫_ℂ).re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hE.tendsto_slope
  refine tendsto_nhds_unique (projection_limit hd hu x) ((he'.mul hc).congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
  exact (eigenspace_slope hA hx hs).symm

/-- For a different energy level, the derivative of the overlap exists even
without a differentiability assumption on the full eigenvector. -/
theorem mixing_coefficient (hA : IsSelfAdjoint (A t)) (hd : HasDerivAt A V t)
    (hu : ContinuousAt u t) (hn : ‖u t‖ = 1)
    (he : ∀ᶠ s in 𝓝 t, A s (u s) = (E s : ℂ) • u s)
    (hx : A t x = (μ : ℂ) • x) (hne : E t ≠ μ) :
    HasDerivAt (fun s => ⟪x, u s⟫_ℂ) (⟪x, V (u t)⟫_ℂ / ((E t : ℂ) - μ)) t := by
  have hd' : (E t : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hne)
  have hz : ⟪x, u t⟫_ℂ = 0 := by
    have hh := (projected_difference hA hx he.self_of_nhds).symm
    have h₀ : (0 : H →L[ℂ] H) (u t) = 0 := rfl
    rw [sub_self, h₀, inner_zero_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd'
  have hE := hellmann_feynman hA hd hu hn he
  have hgap : Tendsto (fun s => (E s : ℂ) - μ) (𝓝[≠] t) (𝓝 ((E t : ℂ) - μ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp
      (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub_const _
  refine hasDerivAt_iff_tendsto_slope.mpr (((projection_limit hd hu x).div hgap hd').congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hgap.eventually_ne hd'] with s hs hs'
  dsimp only [Pi.div_apply]
  rw [projected_slope hA hx hs, div_eq_iff hs', slope_def_module, hz, sub_zero,
    Complex.real_smul, Complex.real_smul]
  ring

/-- The stationary first-order energy correction for A + rV at r = 0. -/
theorem firstOrder_energy {A₀ : H →L[ℂ] H} (hA : IsSelfAdjoint A₀)
    (hu : ContinuousAt u 0) (hn : ‖u 0‖ = 1)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), (A₀ + r • V) (u r) = (E r : ℂ) • u r) :
    HasDerivAt E (⟪u 0, V (u 0)⟫_ℂ).re 0 := by
  have hd : HasDerivAt (fun r : ℝ => A₀ + r • V) V 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add A₀
  exact hellmann_feynman (by simpa using hA) hd hu hn he

end Stationary

end QM.Perturbation
