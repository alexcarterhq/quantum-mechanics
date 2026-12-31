module

public import QM.Coulomb.LocalDecay

/-!
# Maximal late survival and the weak limit of the returning unitary group
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics SpaceDHilbertSpace MeasureTheory Filter Constants
open scoped InnerProductSpace Topology

local notation "X" => SpaceDHilbertSpace 3
variable (H : HydrogenAtom 3) (x : X)

/-- Weak operator convergence along a common sequence. This recovers
the entire bound projection from the propagators alone. -/
theorem weak_return (y : X) :
    Tendsto (fun n => ⟪y,propagator H (lateTime H n) x⟫_ℂ) atTop
      (𝓝 ⟪y,boundFilter H x⟫_ℂ) := by
  have hb := (tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) (late_bound_return H x)
  have hc := (continuum_weak_decay H x y).comp
    ((lateTime_tendsto H).mono_right atTop_le_cocompact)
  simpa only [Function.comp_apply,add_zero,← inner_add_right,propagate_split] using hb.add hc

theorem survival_split (t : ℝ) :
    ⟪x,propagator H t x⟫_ℂ =
      ⟪boundFilter H x,propagator H t (boundFilter H x)⟫_ℂ + continuumAmplitude H x t := by
  rw [← propagate_split H x t,inner_add_right]
  exact congrArg₂ (· + ·)
    (Spectral.event_inner _ (closure_self_adjoint H) ℏ (Set.Iio 0) x x t)
    (Spectral.event_inner _ (closure_self_adjoint H) ℏ (Set.Ici 0) x x t)

theorem survival_bound (t : ℝ) :
    ‖⟪x,propagator H t x⟫_ℂ‖ ≤ ‖boundFilter H x‖ ^ 2 + ‖continuumAmplitude H x t‖ := by
  rw [survival_split]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [propagator,Spectral.norm_evolve,pow_two]

theorem late_amplitude :
    Tendsto (fun n => ⟪x,propagator H (lateTime H n) x⟫_ℂ) atTop
      (𝓝 ((‖boundFilter H x‖ ^ 2 : ℝ) : ℂ)) := by
  have hb := (tendsto_const_nhds (x := boundFilter H x)).inner (𝕜 := ℂ)
    (late_bound_return H x)
  have hc := (continuum_amplitude_decay H x).comp
    ((lateTime_tendsto H).mono_right atTop_le_cocompact)
  simpa only [Function.comp_apply,add_zero,survival_split H x,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow] using hb.add hc

/-- The maximal late survival probability equals the square of the
bound probability for normalized vectors. -/
theorem survival_limsup :
    limsup (fun t => ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2) atTop = (‖boundFilter H x‖ ^ 2) ^ 2 := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    apply limsup_le_of_le (hf := isCoboundedUnder_le_of_le _ (x := 0)
      (fun t => sq_nonneg _))
    have ht := ((continuum_amplitude_decay H x).norm.const_add (‖boundFilter H x‖ ^ 2)).pow 2
    rw [norm_zero,add_zero] at ht
    filter_upwards [(ht.eventually (gt_mem_nhds ha)).filter_mono atTop_le_cocompact] with t h
    exact (pow_le_pow_left₀ (norm_nonneg _) (survival_bound H x t) 2).trans h.le
  · have hb : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2) := by
      refine ⟨(‖x‖ * ‖x‖) ^ 2,?_⟩
      show ∀ᶠ t : ℝ in atTop, ‖⟪x,propagator H t x⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖x‖) ^ 2
      filter_upwards with t
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [propagator,Spectral.norm_evolve] using norm_inner_le_norm (𝕜 := ℂ)
        x (propagator H t x)
    apply le_limsup_of_le hb
    intro b hb'
    have ht := (late_amplitude H x).norm.pow 2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
    exact le_of_tendsto ht ((lateTime_tendsto H).eventually hb')

end QM.Coulomb
