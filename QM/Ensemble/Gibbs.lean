module

public import QM.Ensemble.Heat

/-!
# Gibbs density operators for diagonal Hamiltonians
-/

@[expose] public section
noncomputable section
namespace QM.Ensemble

open QuantumMechanics ContinuousLinearMap MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder Topology ComplexConjugate

open TraceClass
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (B : Wave.EnergyBasis ι H)

def weight (β : ℝ) (i : ι) : ℝ := boltzmann B β i / partition B β

variable [Nonempty ι] {β : ℝ} (hZ : Summable (boltzmann B β))

omit [CompleteSpace H] in
theorem weight_pos (i : ι) (hZ : Summable (boltzmann B β)) : 0 < weight B β i :=
  div_pos (boltzmann_pos B β i) (partition_pos B hZ)

include hZ in
omit [CompleteSpace H] in
theorem weight_hasSum : HasSum (weight B β) 1 := by
  have hs : HasSum (boltzmann B β) (partition B β) := hZ.hasSum
  simpa only [div_self (partition_pos B hZ).ne'] using! hs.div_const (partition B β)

/-- The canonical state at inverse temperature β. -/
def gibbs (B : Wave.EnergyBasis ι H) {β : ℝ} (hZ : Summable (boltzmann B β)) :
    DensityOperator H :=
  state B.modes (weight B β) B.modes.orthonormal.norm_eq_one
    (fun i => (weight_pos B i hZ).le) (weight_hasSum B hZ)

theorem gibbs_mode (i : ι) :
    toOperator (gibbs B hZ).val (B.modes i) = (weight B β i : ℂ) • B.modes i :=
  operator_mode _ _ B.modes.orthonormal (weight_hasSum B hZ).summable i

theorem gibbs_rescale :
    (partition B β : ℂ) • (gibbs B hZ).val = heat B β := by
  have hg := (mixture_hasSum _ _ B.modes.orthonormal.norm_eq_one
    (weight_hasSum B hZ).summable).const_smul (partition B β : ℂ)
  refine hg.unique ((mixture_hasSum _ _ B.modes.orthonormal.norm_eq_one hZ).congr_fun
    fun i => ?_)
  rw [smul_smul,weight,Complex.ofReal_div,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (partition_pos B hZ).ne')]

theorem gibbs_stationary (h : Hbar) (t : ℝ) :
    Commute (Spectral.evolve B.hamiltonian.op B.hamiltonian.isSelfAdjoint_op h t)
      (toOperator (gibbs B hZ).val) :=
  commute_evolve _ B (weight_hasSum B hZ).summable h t

theorem gibbs_readout (A : H →L[ℂ] H) :
    HasSum (fun i => (weight B β i : ℂ) * ⟪B.modes i,A (B.modes i)⟫_ℂ)
      (trace (A • (gibbs B hZ).val)) :=
  trace_pairing _ _ B.modes.orthonormal.norm_eq_one (weight_hasSum B hZ).summable A

theorem gibbs_purity :
    trace (toOperator (gibbs B hZ).val • (gibbs B hZ).val) =
      ((partition B (β+β) / partition B β ^ 2 : ℝ) : ℂ) := by
  refine (gibbs_readout B hZ _).unique ((Complex.hasSum_ofReal.mpr
    ((summable_add B hZ hZ).hasSum.div_const (partition B β ^ 2))).congr_fun fun i => ?_)
  rw [gibbs_mode,inner_smul_right,inner_self_eq_norm_sq_to_K,B.modes.orthonormal.norm_eq_one,
    RCLike.ofReal_one,one_pow,mul_one,← Complex.ofReal_mul,weight,div_mul_div_comm,
    boltzmann_add,pow_two]

end QM.Ensemble
