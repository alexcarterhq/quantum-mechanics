module

public import QM.Lindblad.Modes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Amplitude damping in a rotating frame

The generator has zero Hamiltonian and one jump
√γ |0⟩⟨1|. Populations relax at rate γ, coherences at γ/2.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal

namespace Damping

abbrev Q := Mat (Fin 2)
variable (h : Hbar) (γ : ℝ≥0)

def model : Model (Fin 2) Unit where
  hbar := h
  H := 0
  hermitian := Matrix.isHermitian_zero
  jump _ := !![0, (Real.sqrt γ : ℂ); 0, 0]

theorem generator (X : Q) :
    (model h γ).generator X =
      !![(γ : ℂ) * X 1 1, -((γ : ℂ)/2) * X 0 1;
         -((γ : ℂ)/2) * X 1 0, -(γ : ℂ) * X 1 1] := by
  have hs : (Real.sqrt γ : ℂ) ^ 2 = (γ : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (Real.sq_sqrt γ.val_nonneg)
  rw [Model.generator_eq]
  ext i j
  simp only [model, zero_mul, mul_zero, sub_zero, smul_zero, Fintype.sum_unique,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;>
    rw [← hs] <;> ring

def ground : MState (Fin 2) := MState.pure (Ket.basis 0)

theorem ground_mat : ground.m = !![1,0;0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ground, MState.pure_apply, Ket.basis, Ket.apply]

def excess (X : Q) : Q := !![-X 1 1, 0; 0, X 1 1]

def transverse (X : Q) : Q := !![0, X 0 1; X 1 0, 0]

theorem split (X : Q) : X.trace • ground.m + excess X + transverse X = X := by
  rw [Matrix.trace_fin_two, ground_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [excess, transverse]

theorem ground_stationary : (model h γ).Stationary ground := by
  rw [Model.stationary_iff, generator, ground_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem excess_mode (X : Q) :
    (model h γ).generator (excess X) = ((-(γ : ℝ) : ℝ) : ℂ) • excess X := by
  rw [generator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [excess]

theorem transverse_mode (X : Q) :
    (model h γ).generator (transverse X) =
      ((-((γ : ℝ)/2) : ℝ) : ℂ) • transverse X := by
  rw [generator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transverse]

theorem flow_split (t : ℝ) (X : Q) :
    (model h γ).flow t X =
      X.trace • ground.m + (model h γ).flow t (excess X) +
        (model h γ).flow t (transverse X) := by
  have hfix := ((model h γ).flow_fixed_iff _).mpr
    (((model h γ).stationary_iff ground).mp (ground_stationary h γ))
  conv => lhs; rw [← split X]
  rw [map_add, map_add, map_smul, hfix]

def matrix (t : ℝ) (X : Q) : Q :=
  !![X 0 0 + ((1 : ℂ) - Real.exp (-(γ : ℝ)*t)) * X 1 1,
     (Real.exp (-((γ : ℝ)/2)*t) : ℂ) * X 0 1;
     (Real.exp (-((γ : ℝ)/2)*t) : ℂ) * X 1 0, (Real.exp (-(γ : ℝ)*t) : ℂ) * X 1 1]

theorem flow_eq (t : ℝ) (X : Q) : (model h γ).flow t X = matrix γ t X := by
  rw [flow_split, Model.flow_real_mode _ (excess_mode h γ X),
    Model.flow_real_mode _ (transverse_mode h γ X), ground_mat, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, excess, transverse]
  ring

theorem channel_apply (t : ℝ≥0) (ρ : MState (Fin 2)) :
    ((model h γ).channel t ρ).m = matrix γ t ρ.m := flow_eq h γ t ρ.m

theorem population (t : ℝ≥0) (ρ : MState (Fin 2)) :
    ((model h γ).channel t ρ).m 1 1 =
      (Real.exp (-(γ : ℝ) * t) : ℂ) * ρ.m 1 1 := by
  rw [channel_apply]
  rfl

theorem coherence (t : ℝ≥0) (ρ : MState (Fin 2)) :
    ((model h γ).channel t ρ).m 0 1 =
      (Real.exp (-((γ : ℝ)/2) * t) : ℂ) * ρ.m 0 1 := by
  rw [channel_apply]
  rfl

theorem relaxes (hγ : 0 < γ) (ρ : MState (Fin 2)) :
    Tendsto (fun t => (model h γ).channel t ρ) atTop (𝓝 ground) := by
  have hg : 0 < (γ : ℝ) := hγ
  have he := (model h γ).real_mode_decay (excess_mode h γ ρ.m) (neg_lt_zero.mpr hg)
  have hc := (model h γ).real_mode_decay (transverse_mode h γ ρ.m)
    (neg_lt_zero.mpr (half_pos hg))
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  rw [state_limit_iff]
  simp_rw [Model.channel_state, flow_split h γ _ ρ.m, ρ.tr', one_smul]
  simpa only [Function.comp_def, add_zero] using
    ((tendsto_const_nhds (x := ground.m)).add (he.comp ht)).add (hc.comp ht)

theorem stationary_iff (hγ : 0 < γ) (ρ : MState (Fin 2)) :
    (model h γ).Stationary ρ ↔ ρ = ground :=
  ⟨(model h γ).attracts_unique (relaxes h γ hγ), by rintro rfl; exact ground_stationary h γ⟩

end Damping

end QM.Lindblad
end
