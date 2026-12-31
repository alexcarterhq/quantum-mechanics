module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinHalf
public import QM.AngularMomentum.Standard
public import QM.Bell
public import QM.Spin.Rotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin one half and Stern–Gerlach analyzers

The spin-half operators in the algebraic and Hilbert-space presentations agree.
Angles in the xz plane are measured from +z toward +x. The true outcome denotes
spin +1/2 along the chosen axis and false denotes −1/2.
-/

@[expose] public section
noncomputable section
namespace QM.AngularMomentum.Half

open PhyslibAlpha.Sl2
open AngularMomentumRepresentation

def Jx : Spin.Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (LinearMap.toMatrix' (standard 1).Jx)
def Jy : Spin.Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (LinearMap.toMatrix' (standard 1).Jy)
def Jz : Spin.Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (LinearMap.toMatrix' (standard 1).Jz)

theorem Jx_eq : Jx = (1 / 2 : ℂ) • Spin.pauliX := by
  rw [Jx, toMatrix'_standard_one_Jx, map_smul]
  rfl

theorem Jy_eq : Jy = (1 / 2 : ℂ) • Spin.pauliY := by
  rw [Jy, toMatrix'_standard_one_Jy, map_smul]
  rfl

theorem Jz_eq : Jz = (1 / 2 : ℂ) • Spin.pauliZ := by
  rw [Jz, toMatrix'_standard_one_Jz, map_smul]
  rfl

theorem spinZ_one : spinZ 1 = Jz := by
  rw [Jz_eq, spinZ, Spin.pauliZ, ← map_smul]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [magnetic, spin]

theorem zMinus_eq : Spin.zMinus = projector (1 : Fin 2) := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [projector_apply]

/-- The Hamiltonian of the single-spin experiment is ℏω times Jx. -/
theorem hamiltonian_eq (hbar ω : ℝ) :
    Spin.hamiltonian hbar ω = ((hbar * ω : ℝ) : ℂ) • Jx := by
  rw [Spin.hamiltonian, Jx_eq, smul_smul]
  congr 1
  simp
  ring

private theorem op_smul_mul (c : ℂ) (A B : Spin.Op) : (c • A) * B = c • (A * B) := rfl

private theorem scaled_square {A : Spin.Op} (h : A * A = 1) :
    ((1 / 2 : ℂ) • A) * ((1 / 2 : ℂ) • A) = (1 / 4 : ℂ) • (1 : Spin.Op) := by
  apply ContinuousLinearMap.ext
  intro v
  change (1 / 2 : ℂ) • A ((1 / 2 : ℂ) • A v) = (1 / 4 : ℂ) • v
  rw [map_smul, smul_smul, show A (A v) = v from congrArg (fun B : Spin.Op => B v) h]
  congr 1
  norm_num

theorem spin_squared : Jx * Jx + Jy * Jy + Jz * Jz = (3 / 4 : ℂ) • (1 : Spin.Op) := by
  rw [Jx_eq, Jy_eq, Jz_eq, scaled_square Spin.pauliX_sq, scaled_square Spin.pauliY_sq,
    scaled_square Spin.pauliZ_sq]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, ← add_smul]
  congr 1
  norm_num

/-- A normalized preparation pointed along the polar angle θ. -/
def prepared (θ : ℝ) : Spin.Space :=
  !₂[(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)]

@[simp] theorem prepared_zero : prepared 0 = Spin.initial := by
  simp [prepared, Spin.initial]

theorem norm_prepared (θ : ℝ) : ‖prepared θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [prepared, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    -Complex.ofReal_cos, -Complex.ofReal_sin, Real.norm_eq_abs]

/-- Axis at polar angle β, with y component zero. -/
def direction (β : ℝ) : Bell.Setting :=
  ⟨Real.sin β, Real.cos β, Real.sin_sq_add_cos_sq β⟩

/-- The physical spin component in units of ℏ. -/
def component (a : Bell.Setting) : Spin.Op := (a.x : ℂ) • Jx + (a.z : ℂ) • Jz

theorem component_eq (a : Bell.Setting) :
    component a = (1 / 2 : ℂ) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (Bell.observable a) := by
  have he : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (Bell.observable a) = Spin.axis a.x 0 a.z := by
    simp [Bell.observable, Spin.axis]
  rw [he, Spin.axis_eq, component, Jx_eq, Jz_eq]
  erw [Complex.ofReal_zero, zero_smul ℂ Spin.pauliY, add_zero]
  simp [smul_add, smul_smul, mul_comm]

/-- Reuse the same local projectors as the entangled-pair experiment. -/
def analyzer (a : Bell.Setting) (s : Bool) : Spin.Op := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (Bell.event a s)

theorem analyzer_projection (a : Bell.Setting) (s : Bool) :
    IsStarProjection (analyzer a s) :=
  (Bell.event_projection a s).map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

theorem analyzer_complete (a : Bell.Setting) : analyzer a false + analyzer a true = 1 := by
  rw [analyzer, analyzer, ← map_add, Bell.event_complete, map_one]

theorem analyzer_eigenvalue (a : Bell.Setting) (s : Bool) :
    component a * analyzer a s = ((Bell.sign s : ℂ) / 2) • analyzer a s := by
  rw [component_eq, analyzer, op_smul_mul, ← map_mul, Bell.event_eigenvalue, map_smul,
    smul_smul]
  congr 1
  ring

private theorem analyzer_fst (a : Bell.Setting) (s : Bool) (v : Spin.Space) :
    analyzer a s v 0 =
      (v 0 + (Bell.sign s : ℂ) * ((a.z : ℂ) * v 0 + (a.x : ℂ) * v 1)) / 2 := by
  simp [analyzer, Spin.mat_apply, Bell.event, Bell.observable]
  ring

private theorem analyzer_snd (a : Bell.Setting) (s : Bool) (v : Spin.Space) :
    analyzer a s v 1 =
      (v 1 + (Bell.sign s : ℂ) * ((a.x : ℂ) * v 0 - (a.z : ℂ) * v 1)) / 2 := by
  simp [analyzer, Spin.mat_apply, Bell.event, Bell.observable]
  ring

private theorem analyzer_expectation (a : Bell.Setting) (s : Bool) (v : Spin.Space) :
    Spin.prob (analyzer a s) v = (inner ℂ v (analyzer a s v)).re := by
  have hp := analyzer_projection a s
  have he := ContinuousLinearMap.adjoint_inner_right (analyzer a s) v (analyzer a s v)
  have hfix : analyzer a s (analyzer a s v) = analyzer a s v := by
    change (analyzer a s * analyzer a s) v = _
    rw [hp.isIdempotentElem.eq]
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq, hfix] at he
  rw [he, Spin.prob]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The polarization of an ideal beam determines its splitting ratio. -/
theorem analyzer_probability (a : Bell.Setting) (s : Bool) (θ : ℝ) :
    Spin.prob (analyzer a s) (prepared θ) =
      (1 + Bell.sign s * (a.x * Real.sin θ + a.z * Real.cos θ)) / 2 := by
  have hs := Real.sin_two_mul (θ / 2)
  have hc := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hs hc
  calc
    _ = (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 +
        Bell.sign s * (a.x * Real.sin θ + a.z * Real.cos θ)) / 2 := by
      rw [analyzer_expectation, PiLp.inner_apply, Fin.sum_univ_two, analyzer_fst,
        analyzer_snd, hs, hc]
      simp [RCLike.inner_apply, prepared, -Complex.ofReal_sin, -Complex.ofReal_cos,
        -Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]

/-- The analyzer responds only to the difference between preparation and test angles. -/
theorem stern_gerlach (θ β : ℝ) (s : Bool) :
    Spin.prob (analyzer (direction β) s) (prepared θ) =
      (1 + Bell.sign s * Real.cos (θ - β)) / 2 := by
  rw [analyzer_probability, Real.cos_sub]
  simp only [direction]
  ring

theorem stern_gerlach_up (θ β : ℝ) :
    Spin.prob (analyzer (direction β) true) (prepared θ) = Real.cos ((θ - β) / 2) ^ 2 := by
  rw [stern_gerlach, Real.cos_sq, show 2 * ((θ - β) / 2) = θ - β by ring]
  simp [Bell.sign]
  ring

theorem stern_gerlach_down (θ β : ℝ) :
    Spin.prob (analyzer (direction β) false) (prepared θ) = Real.sin ((θ - β) / 2) ^ 2 := by
  rw [stern_gerlach, Real.sin_sq, Real.cos_sq, show 2 * ((θ - β) / 2) = θ - β by ring]
  simp [Bell.sign]
  ring

theorem prepared_passes (θ : ℝ) :
    analyzer (direction θ) true (prepared θ) = prepared θ := by
  have h : analyzer (direction θ) false (prepared θ) = 0 := by
    have he := stern_gerlach_down θ θ
    simpa [Spin.prob] using he
  have hc := congrArg (fun A : Spin.Op => A (prepared θ)) (analyzer_complete (direction θ))
  simpa [h] using hc

theorem prepared_eigenstate (θ : ℝ) :
    component (direction θ) (prepared θ) = (1 / 2 : ℂ) • prepared θ := by
  have h := congrArg (fun A : Spin.Op => A (prepared θ))
    (analyzer_eigenvalue (direction θ) true)
  simpa [prepared_passes, Bell.sign, mul_apply_eq_comp] using h

/-- Prepare +z and select either x output. Half the particles pass the middle filter. -/
theorem crossed_pass (s : Bool) :
    Spin.prob (analyzer (direction (Real.pi / 2)) s) Spin.initial = 1 / 2 := by
  simpa using stern_gerlach 0 (Real.pi / 2) s

/-- Despite the initial +z preparation, half the selected particles now test −z. -/
theorem crossed_conditional (s : Bool)
    (h : 0 < Spin.prob (analyzer (direction (Real.pi / 2)) s) Spin.initial) :
    Spin.prob Spin.zMinus
      (Spin.postSelect (analyzer (direction (Real.pi / 2)) s) Spin.initial h) = 1 / 2 := by
  rw [Spin.prob_conditional, crossed_pass, Spin.prob_zMinus_apply, analyzer_snd]
  cases s <;> norm_num [direction, Bell.sign, Spin.initial, PiLp.toLp_apply, norm_div]

theorem crossed_joint (s : Bool) :
    Spin.prob Spin.zMinus (analyzer (direction (Real.pi / 2)) s Spin.initial) = 1 / 4 := by
  have h : 0 < Spin.prob (analyzer (direction (Real.pi / 2)) s) Spin.initial := by
    rw [crossed_pass]
    norm_num
  have he := crossed_conditional s h
  rw [Spin.prob_conditional, crossed_pass] at he
  linarith

end QM.AngularMomentum.Half
end
