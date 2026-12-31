module

public import QM.WaveOperators.Cook
public import QM.Coulomb.Graph
import Mathlib.Tactic.Linarith

/-!
# Cook's criterion under a relatively bounded perturbation

For a self-adjoint reference Hamiltonian `B` and a symmetric perturbation
`V` of relative bound below one, the operator sum itself is self-adjoint
on `D(B)`. Thus the criterion reduces to the tail norm of `V U₀(t) x`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace QM.WaveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Relative boundedness on the full reference domain, with a symmetric
perturbation. The coefficients need not be optimal. -/
structure IsPerturbation (B V : H →ₗ.[ℂ] H) : Prop where
  symmetric : V.IsSymmetric
  dom : B.domain ≤ V.domain
  bound : ∃ a b : ℝ, a < 1 ∧ ∀ (x : H) (hx : x ∈ B.domain),
    ‖V ⟨x, dom hx⟩‖ ≤ a * ‖B ⟨x, hx⟩‖ + b * ‖x‖

namespace IsPerturbation
variable {B V : H →ₗ.[ℂ] H} (p : IsPerturbation B V)
include p

omit [CompleteSpace H] in
theorem domain : (B + V).domain = B.domain := by
  rw [LinearPMap.add_domain, inf_eq_left.mpr p.dom]

/-- Kato–Rellich on the original domain. The reverse graph estimate
prevents the closure of the sum from enlarging its domain. -/
theorem selfAdjoint (hb : IsSelfAdjoint B) : IsSelfAdjoint (B + V) := by
  obtain ⟨a, b, ha, hrel⟩ := p.bound
  have he := (LinearPMap.IsSelfAdjoint.isEssentiallySelfAdjoint hb).add_of_relBound
    p.symmetric p.dom ha hrel
  have hd : (B + V).domain ≤ B.domain := inf_le_left
  have hr (x : (B + V).domain) : ‖B (Submodule.inclusion hd x)‖ ≤
      1 / (1 - a) * ‖(B + V) x‖ + (b / (1 - a)) * ‖(x : H)‖ := by
    have h₁ : ‖V ⟨(x : H), x.2.2⟩‖ ≤
        a * ‖B (Submodule.inclusion hd x)‖ + b * ‖(x : H)‖ := hrel x x.2.1
    have h₂ : ‖B (Submodule.inclusion hd x)‖ ≤ ‖(B + V) x‖ + ‖V ⟨(x : H), x.2.2⟩‖ := by
      have hs : B (Submodule.inclusion hd x) = (B + V) x - V ⟨(x : H), x.2.2⟩ :=
        (add_sub_cancel_right _ _).symm
      rw [hs]
      exact norm_sub_le _ _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (sub_pos.mpr ha)]
    linarith
  have hc : (B + V) = (B + V).closure := by
    apply LinearPMap.eq_of_le_of_domain_eq (B + V).le_closure
    refine le_antisymm (B + V).le_closure.1 ?_
    intro x hx
    obtain ⟨v, h₁, h₂⟩ := Coulomb.graph_approximation he.isClosable ⟨x, hx⟩
    obtain ⟨hm, _⟩ := Coulomb.relative_limit hb.isClosed hd hr h₁ h₂
    exact ⟨hm, p.dom hm⟩
  rw [hc]
  exact LinearPMap.isEssentiallySelfAdjoint_def.mp he

variable (h : Hbar) (hb : IsSelfAdjoint B) (d : Direction)

/-- The perturbation applied to an unperturbed trajectory, retaining
the proof of membership in the physical domain. -/
def along (x : B.domain) (t : ℝ) : H :=
  V ⟨_, p.dom (Spectral.preserves_domain B hb h x (d.time t))⟩

theorem cookBound (x : B.domain) {a : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi a))
    (hbound : ∀ t ∈ Ioi a, ‖p.along h hb d x t‖ ≤ g t) :
    CookBound (A := B + V) h hb d x a g := by
  refine ⟨hg, fun t ht => ?_⟩
  have hx := Spectral.preserves_domain B hb h x (d.time t)
  refine ⟨⟨hx, p.dom hx⟩, ?_⟩
  change ‖B ⟨_, hx⟩ + p.along h hb d x t - B ⟨_, hx⟩‖ ≤ g t
  rw [add_sub_cancel_left]
  exact hbound t ht

theorem cook (S : Set H) (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hc : ∀ x ∈ S, ∃ hx : x ∈ B.domain, ∃ a : ℝ,
      IntegrableOn (fun t => ‖p.along h hb d ⟨x, hx⟩ t‖) (Ioi a)) :
    Nonempty (WaveOperator (Dynamics.ofHamiltonian h (B + V) (p.selfAdjoint hb))
      (Dynamics.ofHamiltonian h B hb) d) := by
  apply WaveOperators.cook h _ _ d S hdense
  intro x hx
  obtain ⟨hm, a, ha⟩ := hc x hx
  exact ⟨hm, a, _, p.cookBound h hb d ⟨x, hm⟩ ha (fun _ _ => le_rfl)⟩

end IsPerturbation
end QM.WaveOperators
