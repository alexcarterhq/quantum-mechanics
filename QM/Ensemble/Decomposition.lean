module

public import QM.Ensemble.Diagonal

/-!
# Every density operator admits a trace-norm ensemble decomposition
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : DensityOperator H) (b : HilbertBasis ι ℂ H)

/-- The square root applied to an arbitrary reference basis. The columns
need not be orthogonal, even in finite dimension. -/
def column (i : ι) : H := CFC.sqrt (toOperator ρ.val) (b i)

def mass (i : ι) : ℝ := ‖column ρ b i‖ ^ 2

open Classical in
def direction (i : ι) : H :=
  if column ρ b i = 0 then b i else (‖column ρ b i‖ : ℂ)⁻¹ • column ρ b i

theorem unit_direction (i : ι) : ‖direction ρ b i‖ = 1 := by
  unfold direction
  split
  · exact b.orthonormal.norm_eq_one _
  next hn =>
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem column_eq (i : ι) :
    column ρ b i = (‖column ρ b i‖ : ℂ) • direction ρ b i := by
  unfold direction
  split
  next he => simp [he]
  next hn =>
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)) _).symm

theorem mass_nonneg (i : ι) : 0 ≤ mass ρ b i := sq_nonneg _

theorem mass_sum : HasSum (mass ρ b) 1 := by
  have hs := (CFC.sqrt_nonneg (toOperator ρ.val)).isSelfAdjoint.adjoint_eq
  unfold mass column
  simp_rw [apply_norm_sq_eq_inner_adjoint_right, hs, ← mul_def,
    CFC.sqrt_mul_sqrt_self _ ρ.property.1]
  simpa only [ρ.property.2,Complex.one_re,RCLike.re_to_complex] using!
    Complex.hasSum_re (hasSum_trace ρ.val b)

theorem decomposition : mixture (direction ρ b) (mass ρ b) = ρ.val := by
  apply toOperator_injective
  ext v
  let S := CFC.sqrt (toOperator ρ.val)
  have hs : adjoint S = S := (CFC.sqrt_nonneg (toOperator ρ.val)).isSelfAdjoint.adjoint_eq
  have he : S * S = toOperator ρ.val := CFC.sqrt_mul_sqrt_self _ ρ.property.1
  have hh := (b.hasSum_repr (S v)).mapL S
  change HasSum _ ((S * S) v) at hh
  rw [he] at hh
  refine (operator_apply _ _ (unit_direction ρ b) (mass_sum ρ b).summable v).unique
    (hh.congr_fun fun i => ?_)
  have hc : b.repr (S v) i = ⟪column ρ b i,v⟫_ℂ := by
    rw [HilbertBasis.repr_apply_apply,← adjoint_inner_left,hs]
    rfl
  rw [map_smul,hc]
  change (mass ρ b i : ℂ) • ⟪direction ρ b i,v⟫_ℂ • direction ρ b i =
    ⟪column ρ b i,v⟫_ℂ • column ρ b i
  conv_rhs => rw [column_eq ρ b i,inner_smul_left,Complex.conj_ofReal,smul_smul]
  rw [mass,Complex.ofReal_pow,pow_two,smul_smul,mul_assoc,mul_comm _ (⟪direction ρ b i,v⟫_ℂ),
    mul_assoc,mul_left_comm]

theorem state_eq :
    state (direction ρ b) (mass ρ b) (unit_direction ρ b) (mass_nonneg ρ b) (mass_sum ρ b) =
      ρ := Subtype.ext (decomposition ρ b)

end QM.Ensemble
