module

public import QM.WaveOperators.BornPacket

/-!
# Real analyticity and all coupling derivatives

Convert the convergent time-ordered series into analytic maps on the
entire interval of the kernel test. Derivatives at zero are factorial
multiples of the corresponding wave and matrix coefficients.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace NNReal ENNReal

namespace QM.WaveOperators.Localizer

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {u : ℕ → E} {K c : ℝ}

/-- A vector power series in the real coupling parameter. -/
def realSeries (u : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (u n)

omit [CompleteSpace E] in
theorem realSeries_coeff (u : ℕ → E) (n : ℕ) : (realSeries u).coeff n = u n := by
  simp [FormalMultilinearSeries.coeff, realSeries]

private theorem larger_radius (hK : 0 ≤ K) (hc : |c| * K < 1) :
    ∃ r : ℝ, |c| < r ∧ r * K < 1 := by
  rcases hK.eq_or_lt with hK | hK
  · exact ⟨|c|+1, lt_add_one _, by rw [← hK, mul_zero]; exact zero_lt_one⟩
  obtain ⟨r, h₁, h₂⟩ := exists_between ((lt_div_iff₀ hK).mpr hc)
  exact ⟨r, h₁, (lt_div_iff₀ hK).mp h₂⟩

omit [CompleteSpace E] in
theorem coupling_expansion (hK : 0 ≤ K)
    (hs : ∀ z : ℝ, |z| * K < 1 → HasSum (fun n : ℕ => z ^ n • u n) (f z))
    (hc : |c| * K < 1) :
    ∃ R : ℝ≥0∞, c ∈ Metric.eball (0 : ℝ) R ∧
      HasFPowerSeriesOnBall f (realSeries u) 0 R := by
  obtain ⟨r, hr, hrK⟩ := larger_radius hK hc
  have hr₀ := (abs_nonneg c).trans_lt hr
  let R : ℝ≥0 := ⟨r, hr₀.le⟩
  refine ⟨R, ?_, ?_, ENNReal.coe_pos.mpr (show 0 < R from hr₀), ?_⟩
  · rwa [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  · apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
    have ht := (hs r (by rwa [abs_of_pos hr₀])).summable.tendsto_atTop_zero.norm
    change Tendsto (fun n => ‖realSeries u n‖ * r ^ n) atTop (𝓝 0)
    simpa [Function.comp_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀,
      mul_comm, realSeries_coeff] using ht
  · intro z hz
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, realSeries_coeff, zero_add]
    exact hs z ((mul_le_mul_of_nonneg_right hz.le hK).trans_lt hrK)

theorem coupling_analytic (hK : 0 ≤ K)
    (hs : ∀ z : ℝ, |z| * K < 1 → HasSum (fun n : ℕ => z ^ n • u n) (f z))
    (hc : |c| * K < 1) : AnalyticAt ℝ f c := by
  obtain ⟨_, hm, hp⟩ := coupling_expansion hK hs hc
  exact hp.analyticOnNhd c hm

theorem coupling_derivatives (hK : 0 ≤ K)
    (hs : ∀ z : ℝ, |z| * K < 1 → HasSum (fun n : ℕ => z ^ n • u n) (f z))
    (n : ℕ) : iteratedDeriv n f 0 = n.factorial • u n := by
  obtain ⟨_, _, hp⟩ := coupling_expansion hK hs (c := 0) (by simp)
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul]
  simp [realSeries]

end

local notation "H" => SpaceDHilbertSpace 3
variable (L : Localizer) (P : Particle) (d : Direction)
variable {M N : Localizer} {a c : ℝ} {x y : H}

theorem wave_analytic (h : L.Product M N) (ha : 0 < a) (hx : M.Probe P x)
    (hc : |c| * ratio P M N a < 1) :
    AnalyticAt ℝ (fun z => (P.wave (L.couple z) d).W x) c := by
  refine coupling_analytic (u := L.bornVector P d x) (ratio_nonneg P M N ha) ?_ hc
  intro z hz
  simpa only [← Complex.ofReal_pow, Complex.coe_smul] using! L.wave_hasSum P d z h ha hx hz

theorem matrix_analytic (h : L.Product M N) (ha : 0 < a) (hx : M.Probe P x)
    (hy : M.Probe P y) (hc : |c| * ratio P M N a < 1) :
    AnalyticAt ℝ (fun z => L.matrixElement P z x y) c := by
  refine coupling_analytic (u := L.matrixCoefficient P x y) (ratio_nonneg P M N ha) ?_ hc
  intro z hz
  simp only [Complex.real_smul, Complex.ofReal_pow]
  exact L.matrix_hasSum P z h ha hx hy hz

theorem wave_derivatives (h : L.Product M N) (hx : M.Probe P x) (n : ℕ) :
    iteratedDeriv n (fun z => (P.wave (L.couple z) d).W x) 0 =
      n.factorial • L.bornVector P d x n := by
  refine coupling_derivatives (ratio_nonneg P M N zero_lt_one) ?_ n
  intro z hz
  simpa only [← Complex.ofReal_pow, Complex.coe_smul] using!
    L.wave_hasSum P d z h zero_lt_one hx hz

theorem matrix_derivatives (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) (n : ℕ) :
    iteratedDeriv n (fun z => L.matrixElement P z x y) 0 =
      n.factorial • L.matrixCoefficient P x y n := by
  refine coupling_derivatives (ratio_nonneg P M N zero_lt_one) ?_ n
  intro z hz
  simp only [Complex.real_smul, Complex.ofReal_pow]
  exact L.matrix_hasSum P z h zero_lt_one hx hy hz

theorem second_derivative (h : L.Product M N) (hx : M.Probe P x) (hy : M.Probe P y) :
    iteratedDeriv 2 (fun z => L.matrixElement P z x y) 0 = 2 * L.secondBorn P x y := by
  rw [L.matrix_derivatives P h hx hy, L.matrixCoefficient_two, nsmul_eq_mul,
    show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat]

end QM.WaveOperators.Localizer
