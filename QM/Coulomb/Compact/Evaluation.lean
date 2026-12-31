module

public import QM.Coulomb.Compact.Symbol
public import QM.Coulomb.Compact.Weak
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Point evaluation from a bound on the kinetic graph

Fourier inversion writes evaluation at x as pairing the Fourier transform
of (K + 1)f with an L² kernel of norm independent of x. This applies to
Schwartz representatives and avoids any choice of pointwise values of
general L² classes.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

variable (Q : SpaceDQuantumSystem 3)

/-- The Fourier transform of the shifted kinetic operator on the Schwartz core. -/
def graphProfile (f : 𝓢(Space 3, ℂ)) : SpaceDHilbertSpace 3 :=
  fourierUnitary 3 (Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩ + schwartzIncl volume f)

theorem graphProfile_norm (f : 𝓢(Space 3, ℂ)) :
    ‖graphProfile Q f‖ ≤ ‖Q.kineticOperator ⟨_, schwartz_kinetic Q f⟩‖ +
      ‖schwartzIncl volume f‖ := by
  rw [graphProfile, LinearIsometryEquiv.norm_map]
  exact norm_add_le _ _

theorem graphProfile_ae (f : 𝓢(Space 3, ℂ)) :
    ∀ᵐ p, graphProfile Q f p = ((kineticValue Q p + 1 : ℝ) : ℂ) * 𝓕 f p := by
  obtain ⟨g, hg, hsym⟩ := kinetic_symbol Q f
  rw [graphProfile, hg, map_add, fourierUnitary_apply, fourierUnitary_apply,
    schwartzIncl_fourier_eq, schwartzIncl_fourier_eq, ← map_add]
  filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (𝓕 g + 𝓕 f)]
    with p hp
  exact hp.trans (by rw [_root_.add_apply, hsym, Complex.ofReal_add,
    Complex.ofReal_one, add_mul, one_mul])

def evaluationFactor (x p : Space 3) : ℂ :=
  starRingEnd ℂ (Real.fourierChar ⟪p, x⟫_ℝ : ℂ) * (inverseFactor Q p : ℂ)

theorem evaluationFactor_norm (x p : Space 3) :
    ‖evaluationFactor Q x p‖ = inverseFactor Q p := by
  rw [evaluationFactor, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (inverseFactor_pos Q p).le]

theorem evaluationFactor_mem (x : Space 3) :
    MemLp (evaluationFactor Q x) 2 volume := by
  have hc : Continuous (evaluationFactor Q x) := by
    have hw : Continuous (fun p : Space 3 => (Real.fourierChar ⟪p, x⟫_ℝ : ℂ)) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))
    exact (Complex.continuous_conj.comp hw).mul
      (Complex.continuous_ofReal.comp (inverseFactor_continuous Q))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [evaluationFactor_norm]
  exact inverseFactor_integrable Q

def kernel (x : Space 3) : SpaceDHilbertSpace 3 :=
  (evaluationFactor_mem Q x).toLp _

theorem kernel_norm (x : Space 3) : ‖kernel Q x‖ = ‖kernel Q 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm, l2_norm]
  apply integral_congr_ae
  filter_upwards [(evaluationFactor_mem Q x).coeFn_toLp,
    (evaluationFactor_mem Q 0).coeFn_toLp] with p hx h0
  rw [kernel, kernel, hx, h0, evaluationFactor_norm, evaluationFactor_norm]

/-- The inverse Fourier integral as an inner product with a fixed L² test vector. -/
theorem evaluate (x : Space 3) (f : 𝓢(Space 3, ℂ)) :
    ⟪kernel Q x, graphProfile Q f⟫_ℂ = f x := by
  calc
    _ = 𝓕⁻ (𝓕 f) x := by
      rw [MeasureTheory.L2.inner_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards [(evaluationFactor_mem Q x).coeFn_toLp, graphProfile_ae Q f] with p hp hf
      have hi : ((kineticValue Q p + 1 : ℝ) : ℂ) * (inverseFactor Q p : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inverseFactor,
          mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (symbol_nonneg Q p) zero_lt_one).ne',
          Complex.ofReal_one]
      rw [RCLike.inner_apply, kernel, hp, hf, evaluationFactor, map_mul,
        starRingEnd_self_apply, Complex.conj_ofReal, Circle.smul_def, smul_eq_mul]
      rw [mul_comm _ (inverseFactor Q p : ℂ), mul_mul_mul_comm, hi, one_mul, mul_comm]
    _ = f x := by rw [FourierPair.fourierInv_fourier_eq]

theorem evaluation_bound (f : 𝓢(Space 3, ℂ)) (x : Space 3) :
    ‖f x‖ ≤ ‖kernel Q 0‖ * ‖graphProfile Q f‖ := by
  rw [← evaluate Q x f, ← kernel_norm Q x]
  exact norm_inner_le_norm _ _

/-- The subsequence is common to all spatial locations. -/
theorem pointwise_subsequence (f : ℕ → 𝓢(Space 3, ℂ)) {R : ℝ}
    (hb : ∀ n, ‖graphProfile Q (f n)‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : Space 3, CauchySeq (fun n => f (φ n) x) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨φ, hφ, hs⟩ := weak_subsequence (fun n => graphProfile Q (f n)) hb
  exact ⟨φ, hφ, fun x => by simpa only [evaluate] using hs (kernel Q x)⟩

end QM.Coulomb.Compact

end
