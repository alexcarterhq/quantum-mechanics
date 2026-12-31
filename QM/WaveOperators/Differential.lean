module

public import QM.WaveOperators.Core
import Mathlib.Tactic.Ring

/-!
# The full Schrödinger graph as a distributional equation

For arbitrary square-integrable `u` and `y`, the distributional equation
`−ℏ²Δu/(2m) + V u = y` is equivalent to membership of `(u,y)` in the graph
of the interacting self-adjoint Hamiltonian. Initially the product `V u`
need only be integrable. The equivalence proves that on this graph both
the potential term and the Laplacian are separately square-integrable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter QuantumMechanics SpaceDHilbertSpace
open scoped SchwartzMap Laplacian InnerProductSpace ComplexConjugate

namespace QM.WaveOperators

namespace Potential

variable (V : Potential)

theorem product_integrable (u : SpaceDHilbertSpace 3) :
    Integrable (fun x => (V.val x : ℂ) * u x) :=
  (V.square.ofReal (K := ℂ)).integrable_mul (Lp.memLp u)

/-- Even away from the operator domain the product defines a regular
tempered distribution through its `L¹` class. -/
def product (u : SpaceDHilbertSpace 3) : 𝓢'(Space 3, ℂ) :=
  Lp.toTemperedDistribution ((V.product_integrable u).toL1 _)

theorem product_apply (u : SpaceDHilbertSpace 3) (f : 𝓢(Space 3, ℂ)) :
    V.product u f = ∫ x, f x * ((V.val x : ℂ) * u x) := by
  rw [product, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(V.product_integrable u).coeFn_toL1] with x hx
  rw [hx, smul_eq_mul]

end Potential

namespace Particle

def conjugate (f : 𝓢(Space 3, ℂ)) : 𝓢(Space 3, ℂ) :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjugate_apply (f : 𝓢(Space 3, ℂ)) (x : Space 3) :
    conjugate f x = conj (f x) := rfl

theorem conjugate_involution (f : 𝓢(Space 3, ℂ)) : conjugate (conjugate f) = f := by
  ext1 x
  rw [conjugate_apply, conjugate_apply, starRingEnd_self_apply]

private theorem conjugate_laplacian (f : 𝓢(Space 3, ℂ)) (x : Space 3) :
    Δ (conjugate f) x = conj (Δ f x) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply]
  change Δ (Complex.conjCLE ∘ (⇑f)) x = conj (Δ (⇑f) x)
  rw [InnerProductSpace.laplacian_CLE_comp_left]
  rfl

theorem pairing (u : SpaceDHilbertSpace 3) (f : 𝓢(Space 3, ℂ)) :
    Lp.toTemperedDistribution u (conjugate f) = ⟪schwartzIncl volume f, u⟫_ℂ := by
  rw [Lp.toTemperedDistribution_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with x hx
  rw [conjugate_apply, smul_eq_mul, RCLike.inner_apply,
    show schwartzIncl volume f x = f x from hx, mul_comm]

variable (P : Particle) (V : Potential)

/-- Distributional Schrödinger expression defined on the whole Hilbert space. -/
def expression (u : SpaceDHilbertSpace 3) : 𝓢'(Space 3, ℂ) :=
  ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ) • Δ (Lp.toTemperedDistribution u) +
    V.product u

private theorem kinetic_pairing (u : SpaceDHilbertSpace 3) (f : 𝓢(Space 3, ℂ)) :
    ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ) *
      (Δ (Lp.toTemperedDistribution u)) (conjugate f) =
    ⟪schwartzIncl volume (P.kineticTest f), u⟫_ℂ := by
  rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply,
    ← integral_const_mul, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (P.kineticTest f)]
    with x hx
  rw [conjugate_laplacian, smul_eq_mul, RCLike.inner_apply,
    show schwartzIncl volume (P.kineticTest f) x = P.kineticTest f x from hx,
    kineticTest, _root_.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem potential_pairing (u : SpaceDHilbertSpace 3) (f : 𝓢(Space 3, ℂ))
    (hf : schwartzIncl volume f ∈ V.op.domain) :
    V.product u (conjugate f) = ⟪V.op ⟨_, hf⟩, u⟫_ℂ := by
  rw [V.product_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply (g := V.val) ⟨_, hf⟩,
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) f] with x hv hx
  rw [conjugate_apply, RCLike.inner_apply, hv, show schwartzIncl volume f x = f x from hx,
    map_mul, Complex.conj_ofReal]
  ring

theorem expression_pairing (u : SpaceDHilbertSpace 3) (f : 𝓢(Space 3, ℂ)) :
    P.expression V u (conjugate f) =
      ⟪P.totalCore V ⟨_, P.mem_totalCore_test V f⟩, u⟫_ℂ := by
  have hf := V.domain_le P (P.mem_free_test f)
  change ((-(P.h.val ^ 2 / (2 * P.mass)) : ℝ) : ℂ) *
    (Δ (Lp.toTemperedDistribution u)) (conjugate f) + V.product u (conjugate f) =
    ⟪P.free 3 ⟨_, P.mem_free_test f⟩ + V.op ⟨_, hf⟩, u⟫_ℂ
  rw [inner_add_left, P.free_test, P.kinetic_pairing, potential_pairing V u f hf]

private theorem test_iff (u y : SpaceDHilbertSpace 3) :
    Lp.toTemperedDistribution y = P.expression V u ↔
    ∀ x : (P.totalCore V).domain, ⟪y, (x : SpaceDHilbertSpace 3)⟫_ℂ =
      ⟪u, P.totalCore V x⟫_ℂ := by
  constructor
  · intro he x
    have hx : (x : SpaceDHilbertSpace 3) ∈ SchwartzSubmodule 3 := by
      rw [← P.totalCore_domain V]
      exact x.2
    obtain ⟨f, hf⟩ := hx
    have hx' : x = ⟨_, P.mem_totalCore_test V f⟩ := Subtype.ext hf.symm
    have h := congrArg (fun T : 𝓢'(Space 3, ℂ) => T (conjugate f)) he
    change Lp.toTemperedDistribution y (conjugate f) = P.expression V u (conjugate f) at h
    rw [pairing, P.expression_pairing] at h
    rw [hx', ← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) u]
    exact congrArg (starRingEnd ℂ) h
  · intro he
    ext1 f
    rw [← conjugate_involution f, pairing, P.expression_pairing, ← inner_conj_symm]
    have h := he ⟨_, P.mem_totalCore_test V (conjugate f)⟩
    exact (congrArg (starRingEnd ℂ) h).trans (inner_conj_symm _ _)

/-- Exact graph criterion. The equation on the left has meaning for every
pair of `L²` vectors. No derivative or potential-domain assumption is made. -/
theorem distributional_graph (u y : SpaceDHilbertSpace 3) :
    Lp.toTemperedDistribution y = P.expression V u ↔
      ∃ hu : u ∈ (P.total V).domain, P.total V ⟨u, hu⟩ = y := by
  rw [P.test_iff V, ← P.total_adjoint V]
  have hd := (P.totalCore_essential V).hasDenseDomain
  constructor
  · intro ht
    have hu := LinearPMap.mem_adjoint_domain_of_exists (T := P.totalCore V) u ⟨y, ht⟩
    exact ⟨hu, LinearPMap.adjoint_apply_eq hd ⟨u, hu⟩ ht⟩
  · rintro ⟨hu, rfl⟩ x
    exact LinearPMap.adjoint_isFormalAdjoint hd ⟨u, hu⟩ x

theorem distributional_domain (u : SpaceDHilbertSpace 3) :
    (∃ y : SpaceDHilbertSpace 3, Lp.toTemperedDistribution y = P.expression V u) ↔
      u ∈ (P.free 3).domain := by
  rw [← P.total_domain V]
  exact ⟨fun ⟨y, hy⟩ => ((P.distributional_graph V u y).mp hy).choose,
    fun hu => ⟨_, (P.distributional_graph V u _).mpr ⟨hu, rfl⟩⟩⟩

theorem distributional_regular (u y : SpaceDHilbertSpace 3)
    (hy : Lp.toTemperedDistribution y = P.expression V u) :
    u ∈ (P.free 3).domain ∧ MemLp (fun x => (V.val x : ℂ) * u x) 2 volume := by
  obtain ⟨hu, _⟩ := (P.distributional_graph V u y).mp hy
  exact ⟨hu.1, hu.2⟩

end Particle
end QM.WaveOperators
