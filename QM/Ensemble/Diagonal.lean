module

public import QM.Ensemble.Truncation
public import QM.Wave.EnergyDynamics

/-!
# Diagonal preparations and exact time invariance
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (x : ι → H) (p : ι → ℝ)

theorem operator_apply (hx : ∀ i, ‖x i‖ = 1) (hp : Summable p) (y : H) :
    HasSum (fun i => (p i : ℂ) • ⟪x i,y⟫_ℂ • x i) (toOperator (mixture x p) y) := by
  refine ((operator_hasSum x p hx hp).mapL (ContinuousLinearMap.apply ℂ H y)).congr_fun
    fun i => ?_
  rfl

theorem operator_mode (ho : Orthonormal ℂ x) (hp : Summable p) (i : ι) :
    toOperator (mixture x p) (x i) = (p i : ℂ) • x i := by
  classical
  refine (operator_apply x p ho.norm_eq_one hp (x i)).unique
    ((hasSum_ite_eq i ((p i : ℂ) • x i)).congr_fun fun j => ?_)
  rw [orthonormal_iff_ite.mp ho]
  by_cases hj : j = i <;> simp [hj]

omit [CompleteSpace H] in
theorem ext_modes (b : HilbertBasis ι ℂ H) {A C : H →L[ℂ] H}
    (h : ∀ i, A (b i) = C (b i)) : A = C := by
  ext v
  exact ((b.hasSum_repr v).mapL A).unique (((b.hasSum_repr v).mapL C).congr_fun
    fun i => by rw [map_smul,map_smul,h])

theorem commute_diagonal (b : HilbertBasis ι ℂ H) (hp : Summable p)
    (A : H →L[ℂ] H) (z : ι → ℂ) (hA : ∀ i, A (b i) = z i • b i) :
    Commute A (toOperator (mixture b p)) := by
  apply ext_modes b
  intro i
  change A (toOperator (mixture b p) (b i)) = toOperator (mixture b p) (A (b i))
  rw [operator_mode _ p b.orthonormal hp,hA,map_smul,map_smul,
    hA,operator_mode _ p b.orthonormal hp,smul_comm]

theorem commute_evolve (B : Wave.EnergyBasis ι H) (hp : Summable p)
    (h : Hbar) (t : ℝ) :
    Commute (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t)
      (toOperator (mixture B.modes p)) :=
  commute_diagonal p B.modes hp _ _ (B.evolve_mode h t)

theorem commute_energy (B : Wave.EnergyBasis ι H) (hp : Summable p)
    {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ r, ‖f r‖ ≤ C) :
    Commute (Symmetry.boundedFunction B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op hf hb)
      (toOperator (mixture B.modes p)) :=
  commute_diagonal p B.modes hp _ _ (B.boundedFunction_mode hf hb)

end QM.Ensemble
