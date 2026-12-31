module

public import QM.Wave.Well
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The Dirichlet boundary condition on the closed operator domain

Elements of L² have no intrinsic point values. The spectral condition for
membership in the well Hamiltonian's domain implies absolute convergence
of the differentiated sine series, uniformly in position. The series thus
selects a C¹ representative with well-defined traces at both walls.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace QM.Wave.Well

variable (Q : Well)

theorem energy_factor (n : ℕ) :
    Q.energy n = Q.energy 0 * ((n : ℝ) + 1) ^ 2 := by
  rw [energy_formula, energy_formula]
  simp only [Nat.cast_zero]
  ring

theorem energy_pos (n : ℕ) : 0 < Q.energy n := by
  rw [Q.energy_formula]
  have hh := Q.hbar_pos
  have hm := Q.mass_pos
  have hL := Q.length_pos
  positivity

/-- One factor of the mode index is summable even in the first power.
This leaves enough decay to differentiate the series term by term. -/
theorem coefficients_summable (ψ : Q.hamiltonian.op.domain) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * ‖Q.system.modes.repr (ψ : Q.State) n‖ := by
  let a := fun n => ‖Q.system.modes.repr (ψ : Q.State) n‖
  let w := fun n : ℕ => (n : ℝ) + 1
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  have he : Summable (fun n => (w n ^ 2 * a n) ^ 2) := by
    have h := (Q.system.mem_domain_iff _).mp ψ.property
    refine (h.mul_left ((Q.energy 0)⁻¹ ^ 2)).congr ?_
    intro n
    change (Q.energy 0)⁻¹ ^ 2 *
      ‖(Q.energy n : ℂ) * Q.system.modes.repr (ψ : Q.State) n‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Q.energy_pos n),
      ← mul_pow, Q.energy_factor n]
    have hp := Q.energy_pos 0
    unfold w a
    field_simp
  have hi : Summable (fun n => (w n)⁻¹ ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [w, Nat.cast_add, Nat.cast_one, one_div, inv_pow] using h
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (he.add hi)
  intro n
  change w n * a n ≤ (w n ^ 2 * a n) ^ 2 + (w n)⁻¹ ^ 2
  have hu : w n * a n = (w n ^ 2 * a n) * (w n)⁻¹ := by
    have hp := hw n
    field_simp
  rw [hu]
  exact le_trans (by nlinarith [sq_nonneg (w n ^ 2 * a n - (w n)⁻¹)] :
    (w n ^ 2 * a n) * (w n)⁻¹ ≤ ((w n ^ 2 * a n) ^ 2 + (w n)⁻¹ ^ 2) / 2)
    (by nlinarith [sq_nonneg (w n ^ 2 * a n), sq_nonneg (w n)⁻¹])

/-- The representative given by the full sine series. -/
def representative (ψ : Q.hamiltonian.op.domain) (x : ℝ) : ℂ :=
  ∑' n, Q.system.modes.repr (ψ : Q.State) n * Q.mode n x

theorem representative_left (ψ : Q.hamiltonian.op.domain) : Q.representative ψ 0 = 0 := by
  simp [representative, Q.wall_left]

theorem representative_right (ψ : Q.hamiltonian.op.domain) :
    Q.representative ψ Q.length = 0 := by
  simp [representative, Q.wall_right]

private theorem series_regular (ψ : Q.hamiltonian.op.domain) :
    ContDiff ℝ 1 (Q.representative ψ) ∧
      (∀ x, Summable (fun n => Q.system.modes.repr (ψ : Q.State) n * Q.mode n x)) ∧
      ∀ x, HasSum (fun n => Q.system.modes.repr (ψ : Q.State) n * deriv (Q.mode n) x)
        (deriv (Q.representative ψ) x) := by
  let a := fun n => Q.system.modes.repr (ψ : Q.State) n
  let k := fun n : ℕ => Q.waveNumber (n + 1)
  let f := fun (n : ℕ) (x : ℝ) => a n * Q.mode n x
  let df := fun (n : ℕ) (x : ℝ) => a n * ((Q.amplitude : ℂ) *
    (Complex.cos ((k n : ℂ) * x) * (k n : ℂ)))
  let u := fun n : ℕ => (Q.amplitude * Real.pi / Q.length) * (((n : ℝ) + 1) * ‖a n‖)
  have hu : Summable u := (Q.coefficients_summable ψ).mul_left _
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (f n) (df n x) x := by
    have h : HasDerivAt (fun z : ℂ => (k n : ℂ) * z) (k n : ℂ) (x : ℂ) :=
      hasDerivAt_const_mul _
    exact ((h.csin.comp_ofReal.const_mul (Q.amplitude : ℂ)).const_mul (a n))
  have hb (n : ℕ) (x : ℝ) : ‖df n x‖ ≤ u n := by
    have hk : k n = ((n : ℝ) + 1) * Real.pi / Q.length := by simp [k, waveNumber]
    have hk' : 0 < k n := by
      have hl := Q.length_pos
      rw [hk]
      positivity
    have hcos : ‖Complex.cos ((k n : ℂ) * x)‖ ≤ 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk',
      abs_of_pos Q.amplitude_pos]
    calc
      _ ≤ ‖a n‖ * (Q.amplitude * (1 * k n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcos hk'.le) Q.amplitude_pos.le) (norm_nonneg _)
      _ = _ := by rw [hk]; unfold u; ring
  have hzero : Summable fun n => f n 0 := by simp [f, Q.wall_left]
  have hder (x : ℝ) : HasDerivAt (Q.representative ψ) (∑' n, df n x) x :=
    hasDerivAt_tsum hu hd hb hzero x
  have hx (x : ℝ) : HasSum (fun n => a n * deriv (Q.mode n) x)
      (deriv (Q.representative ψ) x) := by
    rw [(hder x).deriv]
    have hs : Summable (fun n => df n x) :=
      Summable.of_norm_bounded hu (fun n => hb n x)
    refine hs.hasSum.congr_fun ?_
    intro n
    have h : HasDerivAt (fun z : ℂ => (k n : ℂ) * z) (k n : ℂ) (x : ℂ) :=
      hasDerivAt_const_mul _
    exact congrArg (fun z => a n * z)
      (h.csin.comp_ofReal.const_mul (Q.amplitude : ℂ)).deriv
  refine ⟨?_, summable_of_summable_hasDerivAt hu hd hb hzero, hx⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hder x).differentiableAt, ?_⟩
  rw [show deriv (Q.representative ψ) = fun x => ∑' n, df n x from
    funext fun x => (hder x).deriv]
  exact continuous_tsum (fun n => by unfold df; fun_prop) hu hb

/-- The derivative is the convergent series of the derivatives of the modes. -/
theorem representative_deriv_hasSum (ψ : Q.hamiltonian.op.domain) (x : ℝ) :
    HasSum (fun n => Q.system.modes.repr (ψ : Q.State) n * deriv (Q.mode n) x)
      (deriv (Q.representative ψ) x) :=
  (Q.series_regular ψ).2.2 x

theorem representative_C1 (ψ : Q.hamiltonian.op.domain) :
    ContDiff ℝ 1 (Q.representative ψ) := (Q.series_regular ψ).1

/-- The series agrees a.e. with the original L² class. Pointwise convergence
of the chosen series and a.e. convergence along a subsequence of L² partial
sums identify the two limits on one common conull set. -/
theorem representative_ae (ψ : Q.hamiltonian.op.domain) :
    ⇑(ψ : Q.State) =ᵐ[Q.measure] Q.representative ψ := by
  let a := fun n => Q.system.modes.repr (ψ : Q.State) n
  let term := fun n => a n • Q.system.modes n
  let partialSum := fun N : ℕ => ∑ n ∈ Finset.range N, term n
  have hsum : Tendsto partialSum atTop (𝓝 (ψ : Q.State)) :=
    (Q.system.modes.hasSum_repr (ψ : Q.State)).tendsto_sum_nat
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hsum).exists_seq_tendsto_ae
  have hterm (n : ℕ) : ⇑(term n) =ᵐ[Q.measure] fun x => a n * Q.mode n x := by
    unfold term
    rw [Q.system_mode]
    filter_upwards [Lp.coeFn_smul (a n) (Q.vector n), Q.vector_ae n] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have hpartial (N : ℕ) : ⇑(partialSum N) =ᵐ[Q.measure]
      fun x => ∑ n ∈ Finset.range N, term n x :=
    Lp.coeFn_fun_finsetSum _ _
  filter_upwards [hlim, ae_all_iff.mpr hterm, ae_all_iff.mpr hpartial] with x hx ht hp
  have hp' : Tendsto (fun N => partialSum N x) atTop (𝓝 (Q.representative ψ x)) := by
    simp_rw [hp, ht]
    exact ((Q.series_regular ψ).2.1 x).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hx (hp'.comp hs.tendsto_atTop)

/-- Both Dirichlet traces vanish throughout the maximal operator domain. -/
theorem dirichlet (ψ : Q.hamiltonian.op.domain) :
    ∃ f : ℝ → ℂ, ContDiff ℝ 1 f ∧ ⇑(ψ : Q.State) =ᵐ[Q.measure] f ∧
      f 0 = 0 ∧ f Q.length = 0 :=
  ⟨Q.representative ψ, Q.representative_C1 ψ, Q.representative_ae ψ,
    Q.representative_left ψ, Q.representative_right ψ⟩

end QM.Wave.Well
