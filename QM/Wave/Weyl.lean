module

public import QM.Wave.Window
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Weyl relations on the line

Active position translation takes ψ(x) to ψ(x−a). A boost by momentum p
multiplies it by exp(i p x / ℏ). Both transformations are unitary on L².
The central phase in their product keeps track of the order of operations.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace QM.Wave

def translationIsometry (a : ℝ) : Hilbert →ₗᵢ[ℂ] Hilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - a) (measurePreserving_sub_right volume a)

theorem translationIsometry_ae (a : ℝ) (ψ : Hilbert) :
    translationIsometry a ψ =ᵐ[volume] fun x => ψ (x - a) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_sub_right volume a)

/-- Shifts preserve null sets, so an almost-everywhere formula can be shifted
even if the chosen representative of the L² class changes. -/
theorem shift_ae {f g : ℝ → ℂ} (a : ℝ) (he : f =ᵐ[volume] g) :
    (fun x => f (x - a)) =ᵐ[volume] fun x => g (x - a) :=
  (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp he

theorem translationIsometry_zero (ψ : Hilbert) : translationIsometry 0 ψ = ψ := by
  apply Lp.ext
  simpa only [sub_zero] using translationIsometry_ae 0 ψ

theorem translationIsometry_add (a b : ℝ) (ψ : Hilbert) :
    translationIsometry (a + b) ψ = translationIsometry a (translationIsometry b ψ) := by
  apply Lp.ext
  refine (translationIsometry_ae (a + b) ψ).trans ?_
  refine EventuallyEq.trans ?_ ((translationIsometry_ae a _).trans (shift_ae a (translationIsometry_ae b ψ))).symm
  exact Eventually.of_forall fun x => congrArg (fun r => ψ r) (sub_add_eq_sub_sub x a b)

/-- Active translation of a state by distance a. -/
def translation (a : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  LinearIsometryEquiv.ofSurjective (translationIsometry a) fun ψ =>
    ⟨translationIsometry (-a) ψ, by rw [← translationIsometry_add, add_neg_cancel, translationIsometry_zero]⟩

theorem translation_ae (a : ℝ) (ψ : Hilbert) :
    translation a ψ =ᵐ[volume] fun x => ψ (x - a) :=
  translationIsometry_ae a ψ

theorem translation_ae_of_ae (a : ℝ) {ψ : Hilbert} {f : ℝ → ℂ}
    (he : ψ =ᵐ[volume] f) : translation a ψ =ᵐ[volume] fun x => f (x - a) :=
  (translation_ae a ψ).trans (shift_ae a he)

@[simp] theorem translation_zero (ψ : Hilbert) : translation 0 ψ = ψ :=
  translationIsometry_zero ψ

theorem translation_add (a b : ℝ) (ψ : Hilbert) :
    translation (a + b) ψ = translation a (translation b ψ) :=
  translationIsometry_add a b ψ

@[simp] theorem translation_symm (a : ℝ) : (translation a).symm = translation (-a) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (translation a).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← translation_add, add_neg_cancel, translation_zero]

/-- Translation pushes the whole position distribution forward by x ↦ x + a. -/
theorem born_translation (a : ℝ) (ψ : Hilbert) :
    born (translation a ψ) = (born ψ).map (fun x => x + a) := by
  rw [born_congr (translation_ae a ψ)]
  apply Measure.ext
  intro s hs
  have hm := measurePreserving_add_right (volume : Measure ℝ) a
  rw [Measure.map_apply hm.measurable hs, born, born, withDensity_apply _ hs,
    withDensity_apply _ (hm.measurable hs)]
  have he := MeasurePreserving.lintegral_map_equiv
    (fun x => ENNReal.ofReal (‖ψ (x - a)‖ ^ 2)) (MeasurableEquiv.addRight a)
    (hm.restrict_preimage hs)
  change (∫⁻ x in s, ENNReal.ofReal (‖ψ (x - a)‖ ^ 2)) =
    ∫⁻ x in (fun r => r + a) ⁻¹' s, ENNReal.ofReal (‖ψ (x + a - a)‖ ^ 2) at he
  simpa only [add_sub_cancel_right] using he

/-- Joint continuity in the translation parameter and the state. -/
theorem translation_jointly_continuous :
    Continuous fun u : ℝ × Hilbert => translation u.1 u.2 := by
  let g : ℝ × Hilbert → C(ℝ, ℝ) := fun u =>
    ⟨fun x => x - u.1, continuous_id.sub continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst.fst)
  have hm (u : ℝ × Hilbert) : MeasurePreserving (g u) volume volume :=
    measurePreserving_sub_right volume u.1
  exact continuous_snd.compMeasurePreservingLp hg hm ENNReal.ofNat_ne_top

theorem translation_continuous (ψ : Hilbert) : Continuous fun a => translation a ψ :=
  translation_jointly_continuous.curry_left (y := ψ)

namespace FreeParticle

variable (P : FreeParticle)

/-- A real action in units of ℏ gives a scalar of norm one. -/
def centralPhase (r : ℝ) : ℂ :=
  Complex.exp (((r / P.hbar : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_centralPhase (r : ℝ) : ‖P.centralPhase r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem centralPhase_zero : P.centralPhase 0 = 1 := by
  simp [centralPhase]

theorem centralPhase_add (r s : ℝ) :
    P.centralPhase (r + s) = P.centralPhase r * P.centralPhase s := by
  unfold centralPhase
  rw [add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem centralPhase_continuous : Continuous P.centralPhase :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_id.div_const _)).mul continuous_const)

theorem boost_memLp (p : ℝ) (ψ : Hilbert) :
    MemLp (fun x => P.centralPhase (p * x) * ψ x) 2 volume := by
  refine (Lp.memLp ψ).congr_norm ?_ ?_
  · exact (P.centralPhase_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)
  · exact Eventually.of_forall fun x => by simp

def boostL2 (p : ℝ) (ψ : Hilbert) : Hilbert :=
  (P.boost_memLp p ψ).toLp _

theorem boostL2_ae (p : ℝ) (ψ : Hilbert) :
    P.boostL2 p ψ =ᵐ[volume] fun x => P.centralPhase (p * x) * ψ x :=
  (P.boost_memLp p ψ).coeFn_toLp

theorem boostL2_zero (ψ : Hilbert) : P.boostL2 0 ψ = ψ := by
  apply Lp.ext
  simpa using P.boostL2_ae 0 ψ

theorem boostL2_add (p q : ℝ) (ψ : Hilbert) :
    P.boostL2 (p + q) ψ = P.boostL2 p (P.boostL2 q ψ) := by
  apply Lp.ext
  filter_upwards [P.boostL2_ae (p + q) ψ, P.boostL2_ae p (P.boostL2 q ψ),
    P.boostL2_ae q ψ] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, add_mul, centralPhase_add, mul_assoc]

/-- A momentum kick by p acts as multiplication by exp(i p x / ℏ). -/
def boost (p : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toFun := P.boostL2 p
  invFun := P.boostL2 (-p)
  left_inv ψ := by rw [← P.boostL2_add, neg_add_cancel, boostL2_zero]
  right_inv ψ := by rw [← P.boostL2_add, add_neg_cancel, boostL2_zero]
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [P.boostL2_ae p (ψ + φ), Lp.coeFn_add ψ φ,
      Lp.coeFn_add (P.boostL2 p ψ) (P.boostL2 p φ), P.boostL2_ae p ψ, P.boostL2_ae p φ]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₃, Pi.add_apply, h₄, h₅, h₂, mul_add]
  map_smul' c ψ := by
    change P.boostL2 p (c • ψ) = c • P.boostL2 p ψ
    apply Lp.ext
    filter_upwards [P.boostL2_ae p (c • ψ), Lp.coeFn_smul c ψ,
      Lp.coeFn_smul c (P.boostL2 p ψ), P.boostL2_ae p ψ] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₃, Pi.smul_apply, h₄, h₂, smul_eq_mul, mul_left_comm]
  norm_map' ψ := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [P.boostL2_ae p ψ] with x hx
    change ‖P.boostL2 p ψ x‖ = ‖ψ x‖
    rw [hx, norm_mul, norm_centralPhase, one_mul]

theorem boost_ae (p : ℝ) (ψ : Hilbert) :
    P.boost p ψ =ᵐ[volume] fun x => P.centralPhase (p * x) * ψ x :=
  P.boostL2_ae p ψ

theorem boost_ae_of_ae (p : ℝ) {ψ : Hilbert} {f : ℝ → ℂ}
    (he : ψ =ᵐ[volume] f) :
    P.boost p ψ =ᵐ[volume] fun x => P.centralPhase (p * x) * f x := by
  refine (P.boost_ae p ψ).trans ?_
  filter_upwards [he] with x hx
  rw [hx]

@[simp] theorem boost_zero (ψ : Hilbert) : P.boost 0 ψ = ψ :=
  P.boostL2_zero ψ

theorem boost_add (p q : ℝ) (ψ : Hilbert) :
    P.boost (p + q) ψ = P.boost p (P.boost q ψ) :=
  P.boostL2_add p q ψ

@[simp] theorem boost_symm (p : ℝ) : (P.boost p).symm = P.boost (-p) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (P.boost p).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← P.boost_add, add_neg_cancel, boost_zero]

/-- Boosts do not change an instantaneous position probability. -/
theorem born_boost (p : ℝ) (ψ : Hilbert) : born (P.boost p ψ) = born ψ := by
  rw [born_congr (P.boost_ae p ψ)]
  simp only [born, norm_mul, norm_centralPhase, one_mul]

/-- The boost representation is strongly continuous on all states. -/
theorem boost_continuous (ψ : Hilbert) : Continuous fun p => P.boost p ψ := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  refine tendsto_of_dominated (fun q x => P.centralPhase (q * x) * ψ x) (Lp.memLp ψ)
    (Eventually.of_forall fun q => P.boost_ae q ψ) ?_ ?_
  · exact Eventually.of_forall fun q => Eventually.of_forall fun x => by simp
  · filter_upwards [P.boost_ae p ψ] with x hx
    rw [hx]
    exact ((P.centralPhase_continuous.comp (continuous_id.mul continuous_const)).mul
      continuous_const).continuousAt

theorem boost_jointly_continuous :
    Continuous fun u : ℝ × Hilbert => P.boost u.1 u.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun p => (P.boost p).isometry.lipschitzWith) P.boost_continuous

/-- Weyl form of the canonical commutation relation. The sign follows from
the active translation convention T(a)ψ(x) = ψ(x−a). -/
theorem weyl (a p : ℝ) (ψ : Hilbert) :
    P.boost p (translation a ψ) =
      P.centralPhase (p * a) • translation a (P.boost p ψ) := by
  apply Lp.ext
  filter_upwards [P.boost_ae_of_ae p (translation_ae a ψ),
    Lp.coeFn_smul (P.centralPhase (p * a)) (translation a (P.boost p ψ)),
    translation_ae_of_ae a (P.boost_ae p ψ)] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, ← mul_assoc, ← centralPhase_add,
    show p * a + p * (x - a) = p * x by ring]

/-- A rectangular loop of operations returns the state up to its central phase. -/
theorem weyl_loop (a p : ℝ) (ψ : Hilbert) :
    P.boost p (translation a (P.boost (-p) (translation (-a) ψ))) =
      P.centralPhase (p * a) • ψ := by
  rw [P.weyl, ← P.boost_add, add_neg_cancel, boost_zero, ← translation_add,
    add_neg_cancel, translation_zero]

/-- At action πℏ the two orders give opposite vectors, though the same ray. -/
theorem weyl_anticommute {a p : ℝ} (h : p * a = Real.pi * P.hbar) (ψ : Hilbert) :
    P.boost p (translation a ψ) = -translation a (P.boost p ψ) := by
  rw [P.weyl, h, centralPhase, mul_div_cancel_right₀ _ P.hbar_pos.ne',
    Complex.exp_pi_mul_I, neg_one_smul]

theorem weyl_gap {a p : ℝ} (h : p * a = Real.pi * P.hbar) (ψ : Hilbert) :
    ‖P.boost p (translation a ψ) - translation a (P.boost p ψ)‖ = 2 * ‖ψ‖ := by
  rw [P.weyl_anticommute h, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ, norm_smul,
    Real.norm_eq_abs, abs_of_pos zero_lt_two, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- Symmetrically ordered phase-space displacement. Splitting the position
shift into two equal parts fixes a convenient convention for the scalar phase. -/
def displacement (a p : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  ((translation (a / 2)).trans (P.boost p)).trans (translation (a / 2))

theorem displacement_apply (a p : ℝ) (ψ : Hilbert) :
    P.displacement a p ψ = translation (a / 2) (P.boost p (translation (a / 2) ψ)) :=
  rfl

/-- Joint continuity for simultaneous changes in both displacement parameters
and in the input vector. -/
theorem displacement_jointly_continuous :
    Continuous fun u : (ℝ × ℝ) × Hilbert => P.displacement u.1.1 u.1.2 u.2 := by
  have ha : Continuous (fun u : (ℝ × ℝ) × Hilbert => u.1.1 / 2) :=
    continuous_fst.fst.div_const _
  exact translation_jointly_continuous.comp (ha.prodMk
    (P.boost_jointly_continuous.comp (continuous_fst.snd.prodMk
      (translation_jointly_continuous.comp (ha.prodMk continuous_snd)))))

theorem displacement_continuous (ψ : Hilbert) :
    Continuous fun u : ℝ × ℝ => P.displacement u.1 u.2 ψ :=
  P.displacement_jointly_continuous.curry_left (y := ψ)

theorem displacement_ae (a p : ℝ) (ψ : Hilbert) :
    P.displacement a p ψ =ᵐ[volume]
      fun x => P.centralPhase (p * (x - a / 2)) * ψ (x - a) := by
  refine (translation_ae_of_ae (a / 2) (P.boost_ae_of_ae p (translation_ae (a / 2) ψ))).trans ?_
  refine Eventually.of_forall fun x => ?_
  simp only [show x - a / 2 - a / 2 = x - a by ring]

@[simp] theorem displacement_zero_position (p : ℝ) (ψ : Hilbert) :
    P.displacement 0 p ψ = P.boost p ψ := by
  simp [displacement_apply]

@[simp] theorem displacement_zero_momentum (a : ℝ) (ψ : Hilbert) :
    P.displacement a 0 ψ = translation a ψ := by
  rw [displacement_apply, boost_zero, ← translation_add, add_halves]

/-- The projective representation of phase-space addition. The central
factor is the exponential of half of the signed symplectic area over ℏ. -/
theorem displacement_mul (a p b q : ℝ) (ψ : Hilbert) :
    P.displacement a p (P.displacement b q ψ) =
      P.centralPhase ((p * b - q * a) / 2) • P.displacement (a + b) (p + q) ψ := by
  apply Lp.ext
  filter_upwards [P.displacement_ae a p (P.displacement b q ψ),
    shift_ae a (P.displacement_ae b q ψ),
    Lp.coeFn_smul (P.centralPhase ((p * b - q * a) / 2)) (P.displacement (a + b) (p + q) ψ),
    P.displacement_ae (a + b) (p + q) ψ] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← centralPhase_add, ← centralPhase_add, sub_add_eq_sub_sub,
    show p * (x - a / 2) + q * (x - a - b / 2) =
      (p * b - q * a) / 2 + (p + q) * (x - (a + b) / 2) by ring]

@[simp] theorem displacement_symm (a p : ℝ) :
    (P.displacement a p).symm = P.displacement (-a) (-p) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (P.displacement a p).injective
  rw [LinearIsometryEquiv.apply_symm_apply, displacement_mul,
    show (p * -a - -p * a) / 2 = 0 by ring, centralPhase_zero, one_smul,
    add_neg_cancel, add_neg_cancel, displacement_zero_position, boost_zero]

/-- A displacement transports the position law by precisely the position
component. This includes unnormalized states and arbitrary Borel detectors. -/
theorem born_displacement (a p : ℝ) (ψ : Hilbert) :
    born (P.displacement a p ψ) = (born ψ).map (fun x => x + a) := by
  rw [← born_translation, born_congr (P.displacement_ae a p ψ),
    born_congr (translation_ae a ψ)]
  simp only [born, norm_mul, norm_centralPhase, one_mul]

theorem displacement_position_event (a p : ℝ) (ψ : Hilbert) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (born (P.displacement a p ψ)).real ((fun x => x - a) ⁻¹' s) = (born ψ).real s := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) a
  have hs' := (measurePreserving_sub_right (volume : Measure ℝ) a).measurable hs
  rw [born_displacement, Measure.real, Measure.map_apply hm.measurable hs']
  simp only [← preimage_comp, Function.comp_def, add_sub_cancel_right]
  rfl

/-! ## Frequency representation of a phase-space shift -/

/-- Cycles per unit length corresponding to a momentum kick p. -/
def frequencyShift (p : ℝ) : ℝ := p / (2 * Real.pi * P.hbar)

@[simp] theorem momentum_frequencyShift (p : ℝ) : P.momentum (P.frequencyShift p) = p := by
  have hc : 0 < 2 * Real.pi * P.hbar := mul_pos (mul_pos zero_lt_two Real.pi_pos) P.hbar_pos
  rw [momentum, frequencyShift, mul_div_cancel₀ _ hc.ne']

@[simp] theorem frequencyShift_momentum (k : ℝ) : P.frequencyShift (P.momentum k) = k := by
  have hc : 0 < 2 * Real.pi * P.hbar := mul_pos (mul_pos zero_lt_two Real.pi_pos) P.hbar_pos
  rw [frequencyShift, momentum, mul_div_cancel_left₀ _ hc.ne']

theorem momentum_add (u v : ℝ) : P.momentum (u + v) = P.momentum u + P.momentum v := by
  rw [momentum, momentum, momentum, mul_add]

theorem momentum_sub (u v : ℝ) : P.momentum (u - v) = P.momentum u - P.momentum v := by
  rw [momentum, momentum, momentum, mul_sub]

/-- A displacement acts on frequency amplitudes by interchanging its two
parameters with a sign and the conversion factors for cyclic frequency. -/
def dualDisplacement (a p : ℝ) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  P.displacement (P.frequencyShift p) (P.momentum (-a))

theorem dualDisplacement_ae (a p : ℝ) (ψ : Hilbert) :
    P.dualDisplacement a p ψ =ᵐ[volume]
      fun k => P.centralPhase (-a * (P.momentum k - p / 2)) * ψ (k - P.frequencyShift p) := by
  refine (P.displacement_ae (P.frequencyShift p) (P.momentum (-a)) ψ).trans ?_
  refine Eventually.of_forall fun k => ?_
  have he : P.momentum (-a) * (k - P.frequencyShift p / 2) =
      -a * (P.momentum k - p / 2) := by
    calc
      _ = -a * (P.momentum k - P.momentum (P.frequencyShift p) / 2) := by
        unfold momentum
        ring
      _ = _ := by rw [momentum_frequencyShift]
  simp only [he]

/-- In the frequency representation the translated momentum law is exact
for every Borel detector, including events of probability zero. -/
theorem momentumLaw_dualDisplacement (a p : ℝ) (ψ : Hilbert) :
    P.momentumLaw (P.dualDisplacement a p ψ) = (P.momentumLaw ψ).map (fun r => r + p) := by
  rw [momentumLaw, dualDisplacement, born_displacement, momentumLaw,
    Measure.map_map P.momentum_continuous.measurable
      (measurePreserving_add_right (volume : Measure ℝ) _).measurable,
    Measure.map_map (measurePreserving_add_right (volume : Measure ℝ) _).measurable
      P.momentum_continuous.measurable]
  congr 1
  funext k
  simp only [Function.comp_apply, momentum_add, momentum_frequencyShift]

/-- Free evolution takes a phase-space displacement (a,p) to (a+tp/m,p).
The balanced phase convention makes this an exact vector identity. -/
theorem frequencyFlow_dualDisplacement (t a p : ℝ) (ψ : Hilbert) :
    P.frequencyFlow t (P.dualDisplacement a p ψ) =
      P.dualDisplacement (a + t * p / P.mass) p (P.frequencyFlow t ψ) := by
  apply Lp.ext
  filter_upwards [P.frequencyFlow_ae t (P.dualDisplacement a p ψ),
    P.dualDisplacement_ae a p ψ,
    P.dualDisplacement_ae (a + t * p / P.mass) p (P.frequencyFlow t ψ),
    shift_ae (P.frequencyShift p) (P.frequencyFlow_ae t ψ)] with k h₁ h₂ h₃ h₄
  have hp : ∀ u, P.phase t u = P.centralPhase (-t * P.energy u) := fun _ => rfl
  rw [h₁, h₃, h₄, evolve, evolve, hp, hp, h₂, ← mul_assoc, ← mul_assoc,
    ← centralPhase_add, ← centralPhase_add]
  have hm := P.mass_pos.ne'
  rw [show -t * P.energy k + -a * (P.momentum k - p / 2) =
    -(a + t * p / P.mass) * (P.momentum k - p / 2) +
      -t * P.energy (k - P.frequencyShift p) by
        rw [energy, energy, momentum_sub, momentum_frequencyShift]
        field_simp
        ring]

/-- The complete filtered output, before renormalization, transforms with
the state when the aperture is translated by the same distance. -/
theorem displacement_window (a p : ℝ) (ψ : Hilbert) {s r : Set ℝ}
    (hs : MeasurableSet s) (hr : MeasurableSet r) (hshift : ∀ x, x ∈ r ↔ x - a ∈ s) :
    window hr (P.displacement a p ψ) = P.displacement a p (window hs ψ) := by
  apply Lp.ext
  filter_upwards [window_ae hr (P.displacement a p ψ), P.displacement_ae a p ψ,
    P.displacement_ae a p (window hs ψ), shift_ae a (window_ae hs ψ)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hx : x - a ∈ s
  · rw [indicator_of_mem ((hshift x).mpr hx), indicator_of_mem hx, h₂]
  · rw [indicator_of_notMem (mt (hshift x).mp hx), indicator_of_notMem hx, mul_zero]

theorem displacement_position_projection (a p : ℝ) (ψ : Hilbert) {s : Set ℝ}
    (hs : MeasurableSet s) :
    window (hs.preimage (measurePreserving_sub_right (volume : Measure ℝ) a).measurable)
      (P.displacement a p ψ) = P.displacement a p (window hs ψ) :=
  P.displacement_window a p ψ hs _ (fun _ => Iff.rfl)

theorem dualDisplacement_momentum_window (a p : ℝ) (ψ : Hilbert) {s : Set ℝ}
    (hs : MeasurableSet s) :
    window ((hs.preimage (measurePreserving_sub_right (volume : Measure ℝ) p).measurable).preimage
      P.momentum_continuous.measurable) (P.dualDisplacement a p ψ) =
    P.dualDisplacement a p (window (hs.preimage P.momentum_continuous.measurable) ψ) := by
  refine P.displacement_window _ _ _ _ _ fun k => ?_
  simp only [mem_preimage, momentum_sub, momentum_frequencyShift]

/-! ## A balanced two-path readout of the loop phase -/

/-- A balanced interferometer compares a reference path with the Weyl loop.
Each path acquires a factor 1/√2 at splitting and again at recombination. -/
def brightOutput (a p : ℝ) (ψ : Hilbert) : Hilbert :=
  (2 : ℝ)⁻¹ • (ψ + P.boost p (translation a (P.boost (-p) (translation (-a) ψ))))

/-- The second output uses the difference of the same two paths. -/
def darkOutput (a p : ℝ) (ψ : Hilbert) : Hilbert :=
  (2 : ℝ)⁻¹ • (ψ - P.boost p (translation a (P.boost (-p) (translation (-a) ψ))))

theorem centralPhase_re (r : ℝ) : (P.centralPhase r).re = Real.cos (r / P.hbar) :=
  Complex.exp_ofReal_mul_I_re _

/-- The reference and loop phases interfere constructively at zero area. -/
theorem loop_bright (a p : ℝ) (ψ : Hilbert) :
    ‖P.brightOutput a p ψ‖ ^ 2 =
      (1 + Real.cos (p * a / P.hbar)) / 2 * ‖ψ‖ ^ 2 := by
  have hs : ψ + P.centralPhase (p * a) • ψ = ((1 : ℂ) + P.centralPhase (p * a)) • ψ := by
    rw [add_smul, one_smul]
  rw [brightOutput, P.weyl_loop, hs, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two),
    norm_add_sq (𝕜 := ℂ), RCLike.inner_apply, norm_one, norm_centralPhase, map_one, mul_one]
  have hre : RCLike.re (P.centralPhase (p * a)) = Real.cos (p * a / P.hbar) :=
    P.centralPhase_re _
  rw [hre]
  ring

theorem loop_dark (a p : ℝ) (ψ : Hilbert) :
    ‖P.darkOutput a p ψ‖ ^ 2 =
      (1 - Real.cos (p * a / P.hbar)) / 2 * ‖ψ‖ ^ 2 := by
  have hs : ψ - P.centralPhase (p * a) • ψ = ((1 : ℂ) - P.centralPhase (p * a)) • ψ := by
    rw [sub_smul, one_smul]
  rw [darkOutput, P.weyl_loop, hs, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two),
    norm_sub_sq (𝕜 := ℂ), RCLike.inner_apply, norm_one, norm_centralPhase, map_one, mul_one]
  have hre : RCLike.re (P.centralPhase (p * a)) = Real.cos (p * a / P.hbar) :=
    P.centralPhase_re _
  rw [hre]
  ring

theorem loop_total (a p : ℝ) (ψ : Hilbert) :
    ‖P.brightOutput a p ψ‖ ^ 2 + ‖P.darkOutput a p ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [loop_bright, loop_dark]
  ring

/-- At action πℏ a normalized input exits through the second port with certainty. -/
theorem loop_switch {a p : ℝ} (h : p * a = Real.pi * P.hbar)
    {ψ : Hilbert} (hψ : ‖ψ‖ = 1) :
    ‖P.brightOutput a p ψ‖ ^ 2 = 0 ∧ ‖P.darkOutput a p ψ‖ ^ 2 = 1 := by
  rw [loop_bright, loop_dark, h, mul_div_cancel_right₀ _ P.hbar_pos.ne', Real.cos_pi, hψ]
  constructor <;> ring

end FreeParticle
end QM.Wave

end
