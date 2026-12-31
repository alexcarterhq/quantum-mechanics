module

public import QM.WaveOperators.DollardTest
import Mathlib.Tactic.Ring

/-!
# Second spatial derivatives of a variable phase

The conjugated second derivative of `exp(rg)f` is a quadratic polynomial
in `r`. Interpolating at `0,1,−1` leaves only three fixed compactly
supported test derivatives. This avoids estimates of the singular
symbol outside the support of a probe.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantumMechanics SpaceDHilbertSpace Constants
open scoped Topology InnerProductSpace FourierTransform SchwartzMap ContDiff LineDeriv Laplacian

namespace QM.WaveOperators.Dollard

section SpatialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def D (v : E) (f : E → ℂ) (x : E) : ℂ := fderiv ℝ f x v

private def T (r : ℂ) (g f : E → ℂ) (x : E) : ℂ :=
  Complex.exp (r * g x) * f x

variable {g f : E → ℂ} {x : E}

private theorem D_twist (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x)
    (r : ℂ) (v : E) :
    D v (T r g f) x = Complex.exp (r * g x) * (D v f x + r * D v g x * f x) := by
  have hd := ((hg.hasFDerivAt.const_mul r).cexp.mul hf.hasFDerivAt).fderiv
  change fderiv ℝ (T r g f) x = _ at hd
  rw [D, hd]
  simp only [D, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem D_diff (hf : ContDiffAt ℝ ∞ f x) (v : E) : DifferentiableAt ℝ (D v f) x :=
  ((hf.fderiv_right (m := 1) (by simp)).clm_apply (contDiffAt_const (c := v))).differentiableAt
    one_ne_zero

private theorem D_twist_near (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x)
    (r : ℂ) (v : E) :
    D v (T r g f) =ᶠ[𝓝 x] T r g (fun y => D v f y + r * D v g y * f y) := by
  filter_upwards [(hg.of_le (m := 1) (by simp)).eventually (by simp),
    (hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hf'
  exact D_twist (hy.differentiableAt one_ne_zero) (hf'.differentiableAt one_ne_zero) r v

private theorem D2_poly (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ∃ a b c : ℂ, ∀ r : ℂ, Complex.exp (-(r * g x)) * D v (D v (T r g f)) x =
      a + r * b + r ^ 2 * c := by
  refine ⟨D v (D v f) x, D v (D v g) x * f x + 2 * D v g x * D v f x,
    D v g x ^ 2 * f x, fun r => ?_⟩
  have hg₁ := hg.differentiableAt (by simp)
  have hf₁ := hf.differentiableAt (by simp)
  let u := fun y => D v f y + r * D v g y * f y
  have hu := ((D_diff hf v).hasFDerivAt.add
    (((D_diff hg v).hasFDerivAt.const_mul r).mul hf₁.hasFDerivAt))
  change HasFDerivAt u _ x at hu
  have he : D v (D v (T r g f)) x = D v (T r g u) x :=
    congrArg (fun l : E →L[ℝ] ℂ => l v) (D_twist_near hg hf r v).fderiv_eq
  rw [he, D_twist hg₁ hu.differentiableAt r v, ← mul_assoc, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, show D v u x = fderiv ℝ u x v from rfl, hu.fderiv]
  simp only [D, u, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Conjugated second directional derivatives are recovered from three
fixed parameter values. -/
private theorem second_interpolation (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x)
    (v : E) (z : ℂ) :
    let w := fun r : ℂ => Complex.exp (-(r * g x)) * D v (D v (T r g f)) x
    w z = (1 - z ^ 2) * w 0 + (z * (z+1) / 2) * w 1 + (z * (z-1) / 2) * w (-1) := by
  obtain ⟨a,b,c,h⟩ := D2_poly hg hf v
  simp only [h]
  ring

end SpatialDerivatives

variable (A : HydrogenAtom 3)

/-- The phase exponent at unit logarithmic time. -/
def exponent (ξ : Space 3) : ℂ :=
  ((-symbol A ξ / ℏ.val : ℝ) : ℂ) * Complex.I

theorem exponent_smooth {ξ : Space 3} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ (exponent A) ξ :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    ((symbol_smooth A hξ).neg.div_const ℏ.val)).mul contDiffAt_const

theorem phase_exponent (r : ℝ) (ξ : Space 3) :
    phase ℏ r (symbol A ξ) = Complex.exp ((r : ℂ) * exponent A ξ) := by
  unfold phase exponent
  congr 1
  push_cast
  ring

namespace Test

variable (u : Test)

private theorem twist_T (r : ℝ) :
    ⇑(u.twist A r).schwartz = T (r : ℂ) (exponent A) u.f := by
  funext ξ
  change (u.twist A r).f ξ = _
  rw [u.twist_apply, phase_exponent]
  rfl

private theorem twist_D2 (r : ℝ) (v ξ : Space 3) :
    ∂_{v} (∂_{v} (u.twist A r).schwartz) ξ =
      D v (D v (T (r : ℂ) (exponent A) u.f)) ξ := by
  rw [← twist_T]
  rfl

theorem laplacian_interpolation (r : ℝ) {ξ : Space 3} (hξ : ξ ≠ 0) :
    let w := fun s : ℝ => phase ℏ (-s) (symbol A ξ) * (Δ (u.twist A s).schwartz) ξ
    w r = (1 - (r : ℂ) ^ 2) * w 0 + ((r : ℂ) * (r+1) / 2) * w 1 +
      ((r : ℂ) * (r-1) / 2) * w (-1) := by
  let b := stdOrthonormalBasis ℝ (Space 3)
  simp only [SchwartzMap.laplacian_eq_sum b, _root_.sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := second_interpolation (exponent_smooth A hξ) (u.smooth.contDiffAt (x := ξ))
    (b i) (r : ℂ)
  simp only [phase_exponent, twist_D2, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero, neg_mul, neg_neg] at he ⊢
  exact he

end Test
end QM.WaveOperators.Dollard
