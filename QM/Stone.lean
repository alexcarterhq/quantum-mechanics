module

public import QM.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stone's correspondence and uniqueness of strong evolution

We characterize a physical propagator by four group and continuity
conditions. Its Hamiltonian, including the domain, is unique. In the
other direction we prove existence and uniqueness of a strong solution
from initial data in the Hamiltonian's domain.
-/

@[expose] public section
noncomputable section
namespace QM.Spectral

open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (h : Hbar) (T : H →ₗ.[ℂ] H)

/-- Strong solutions stay in the operator domain at every time. -/
def IsSolution (ψ : ℝ → H) : Prop :=
  ∃ hdom : ∀ t, ψ t ∈ T.domain, ∀ t, HasDerivAt ψ
    ((-Complex.I / (h.val : ℂ)) • T ⟨ψ t, hdom t⟩) t

omit [CompleteSpace H] in
/-- Changing from physical time to the positive exponential convention. -/
private theorem rescaled_solution {ψ : ℝ → H} (hψ : IsSolution h T ψ) :
    ∃ hdom : ∀ s, ψ (-h.val * s) ∈ T.domain,
      ∀ s, HasDerivAt (fun r => ψ (-h.val * r))
        (Complex.I • T ⟨_, hdom s⟩) s := by
  obtain ⟨hmem, hd⟩ := hψ
  refine ⟨fun _ => hmem _, fun s => ?_⟩
  have ht : HasDerivAt (fun r : ℝ => -h.val * r) (-h.val) s := by
    simpa using (hasDerivAt_id' s).const_mul (-h.val)
  have hc := (hd (-h.val * s)).scomp s ht
  have hn : (h.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.ne'
  have hs : ((-h.val : ℝ) : ℂ) * (-Complex.I / (h.val : ℂ)) = Complex.I := by
    push_cast
    field_simp
  rw [← Complex.coe_smul, smul_smul, hs] at hc
  exact hc

omit [CompleteSpace H] in
/-- Symmetry is enough for uniqueness. Self-adjointness supplies existence. -/
theorem solution_unique (symm : T.IsSymmetric) {ψ φ : ℝ → H} (hψ : IsSolution h T ψ)
    (hφ : IsSolution h T φ) (h₀ : ψ 0 = φ 0) : ψ = φ := by
  obtain ⟨hm, hd⟩ := rescaled_solution h T hψ
  obtain ⟨hn, he⟩ := rescaled_solution h T hφ
  have heq := hasDerivAt_generator_unique (y := fun r => ψ (-h.val * r))
    (z := fun r => φ (-h.val * r)) symm hm hn hd he (by simpa using h₀)
  funext t
  simpa only [unscale] using heq (scale h * t)

theorem existsUnique_solution (sa : IsSelfAdjoint T) (x : T.domain) :
    ∃! ψ, IsSolution h T ψ ∧ ψ 0 = (x : H) := by
  let φ := fun s => evolve T sa h s (x : H)
  have hφ : IsSolution h T φ := ⟨preserves_domain T sa h x, derivative T sa h x⟩
  have h₀ : φ 0 = x := by simp [φ]
  refine ⟨φ, ⟨hφ, h₀⟩, fun ψ hψ => ?_⟩
  exact solution_unique h T (LinearPMap.IsSelfAdjoint.isSymmetric sa) hψ.1 hφ
    (hψ.2.trans h₀.symm)

/-- The derivative at zero recovers the Hamiltonian on its exact domain. -/
theorem generator_at_zero (sa : IsSelfAdjoint T) (x : T.domain) :
    (Complex.I * (h.val : ℂ)) • deriv (fun r => evolve T sa h r (x : H)) 0 = T x := by
  rw [schrodinger, intertwines, evolve_zero, one_apply_eq_self]

/-- Equality of the propagators as operators forces equality of both the domains
and the actions on those domains. -/
theorem hamiltonian_unique (sa : IsSelfAdjoint T) {S : H →ₗ.[ℂ] H}
    (sb : IsSelfAdjoint S) (he : evolve T sa h = evolve S sb h) : T = S := by
  apply LinearPMap.ext
  · ext x
    rw [domain_iff_differentiable T sa h x 0, domain_iff_differentiable S sb h x 0, he]
  · intro x hx hy
    rw [← generator_at_zero h T sa ⟨x, hx⟩, ← generator_at_zero h S sb ⟨x, hy⟩, he]

/-- Physical-time strongly continuous unitary group. Strong continuity is
a statement about the trajectories of vectors. -/
structure IsPropagator (U : ℝ → H →L[ℂ] H) : Prop where
  zero : U 0 = 1
  add : ∀ t s, U (t + s) = U t * U s
  unitary : ∀ t, U t ∈ _root_.unitary (H →L[ℂ] H)
  continuous : ∀ x, Continuous (fun t => U t x)

theorem propagator (sa : IsSelfAdjoint T) : IsPropagator (evolve T sa h) :=
  ⟨evolve_zero T sa h, evolve_add T sa h, unitary T sa h, strong_continuity T sa h⟩

/-- Stone's theorem with physical units. The normalization of time is fixed
before asserting uniqueness of the self-adjoint Hamiltonian. -/
theorem stone {U : ℝ → H →L[ℂ] H} (hu : IsPropagator U) :
    ∃! A : H →ₗ.[ℂ] H, ∃ sa : IsSelfAdjoint A, evolve A sa h = U := by
  let V := fun s : ℝ => U (-h.val * s)
  have hv₀ : V 0 = 1 := by simp [V, hu.zero]
  have hvadd : ∀ s t, V (s + t) = V s * V t := by
    intro s t
    rw [show V (s + t) = U (-h.val * (s + t)) from rfl, mul_add, hu.add]
  have hvunit : ∀ s, V s ∈ _root_.unitary (H →L[ℂ] H) := fun _ => hu.unitary _
  have hvcont : ∀ x : H, Continuous (fun s => V s x) :=
    fun x => (hu.continuous x).comp (continuous_const.mul continuous_id)
  let A := (stoneCandidateGenerator (U := V) hvadd).closure
  have ha : IsSelfAdjoint A := LinearPMap.isEssentiallySelfAdjoint_def.mp
    (stoneCandidateGenerator_isEssentiallySelfAdjoint hvadd hv₀ hvunit hvcont)
  have he : evolve A ha h = U := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    have hr := stoneCandidateGenerator_reconstruction hv₀ hvadd hvunit hvcont x (scale h * t)
    change U (-h.val * (scale h * t)) x = evolve A ha h t x at hr
    rw [unscale] at hr
    exact hr.symm
  refine ⟨A, ⟨ha, he⟩, ?_⟩
  rintro S ⟨hs, hsU⟩
  exact hamiltonian_unique h S hs ha (hsU.trans he.symm)

end QM.Spectral
