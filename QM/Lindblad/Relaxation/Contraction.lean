module

public import QM.Lindblad.Relaxation.Compact

/-!
# Uniform geometric decay of centered observables

There are a common sampling period T and a contraction factor c < 1,
depending only on the model and its faithful stationary state. At every
nonnegative t the quadratic form is bounded by c^⌊t/T⌋ times its initial
value. This requires no assumed spectral gap or diagonalization.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Model

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] (M : Model d ι)

theorem observable_real_scale (t c : ℝ) (B : Mat d) :
    M.observable t (c • B) = c • M.observable t B := by
  rw [← Complex.coe_smul, M.observable_smul, Complex.coe_smul]

theorem contraction_step {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) :
    ∃ T c : ℝ, 0 < T ∧ 0 ≤ c ∧ c < 1 ∧ ∀ B : Mat d, (ρ.m * B).trace = 0 →
      quadratic ρ (M.observable T B) ≤ c * quadratic ρ B := by
  obtain ⟨T,hT,ht⟩ := M.strict_time h hp hc
  have hk : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ B ∈ centeredSphere ρ,
      quadratic ρ (M.observable T B) ≤ c * quadratic ρ B := by
    by_cases he : (centeredSphere ρ).Nonempty
    · have hd {B : Mat d} (hb : B ∈ centeredSphere ρ) :=
        quadratic_pos hp (centeredSphere_ne hb)
      have hr := ((quadratic_continuous ρ).comp (M.observable_continuous T)).continuousOn.div
        (quadratic_continuous ρ).continuousOn (fun _ hb => (hd hb).ne')
      obtain ⟨X,hX,hm⟩ := (centeredSphere_compact ρ).exists_isMaxOn he hr
      refine ⟨quadratic ρ (M.observable T X) / quadratic ρ X,
        div_nonneg (quadratic_nonneg _ _) (hd hX).le,
        (div_lt_one (hd hX)).mpr (ht X hX), fun B hB => ?_⟩
      exact (div_le_iff₀ (hd hB)).mp (hm hB)
    exact ⟨0, le_rfl, zero_lt_one, fun B hB => (he ⟨B,hB⟩).elim⟩
  obtain ⟨c,hc₀,hc₁,hc'⟩ := hk
  refine ⟨T,c,hT,hc₀,hc₁,fun B hB => ?_⟩
  by_cases hb : B = 0
  · simp [hb, M.observable_zero_op, quadratic]
  have hn := hc' _ (centeredSphere_normalize hB hb)
  rw [M.observable_real_scale, quadratic_scale, quadratic_scale, mul_left_comm c] at hn
  exact (mul_le_mul_iff_right₀ (pow_pos (inv_pos.mpr (norm_pos_iff.mpr hb)) _)).mp hn

theorem geometric_decay {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) :
    ∃ T c : ℝ, 0 < T ∧ 0 ≤ c ∧ c < 1 ∧ ∀ B : Mat d, (ρ.m * B).trace = 0 →
      ∀ t : ℝ, 0 ≤ t →
        quadratic ρ (M.observable t B) ≤ c ^ ⌊t/T⌋₊ * quadratic ρ B := by
  obtain ⟨T,c,hT,hc₀,hc₁,hs⟩ := M.contraction_step h hp hc
  refine ⟨T,c,hT,hc₀,hc₁,fun B hB t ht => ?_⟩
  have hn (n : ℕ) :
      quadratic ρ (M.observable (n*T) B) ≤ c^n * quadratic ρ B := by
    induction n with
    | zero => simp [M.observable_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, M.observable_add, pow_succ', mul_assoc]
      exact (hs _ ((M.observable_mean h B _).trans hB)).trans
        (mul_le_mul_of_nonneg_left ih hc₀)
  have hle : (⌊t/T⌋₊ : ℝ)*T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  exact (M.quadratic_antitone h B hle).trans (hn _)

theorem centered_limit {ρ : MState d} (h : M.Stationary ρ) (hp : ρ.m.PosDef)
    (hc : M.ScalarCommutant) {B : Mat d} (hb : (ρ.m * B).trace = 0) :
    Tendsto (fun t => M.observable t B) atTop (𝓝 0) := by
  obtain ⟨T,c,hT,hc₀,hc₁,hs⟩ := M.geometric_decay h hp hc
  obtain ⟨b,hb₀,hb'⟩ := quadratic_base hp
  have ht : Tendsto (fun t : ℝ => ⌊t/T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)
  have hlim : Tendsto (fun t : ℝ => Real.sqrt (c ^ ⌊t/T⌋₊ * quadratic ρ B / b))
      atTop (𝓝 0) := by
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).comp ht
    simpa only [Function.comp_def, zero_mul, zero_div, Real.sqrt_zero] using
      ((hl.mul_const (quadratic ρ B)).div_const b).sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hb₀, mul_comm _ b]
  exact (hb' _ ((M.observable_mean h B t).trans hb)).trans (hs B hb t ht)

end Model

end QM.Lindblad
end
