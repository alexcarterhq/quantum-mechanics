module

public import QM.Coulomb.Compact.Local
public import QM.Coulomb.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Relative compactness on the exact operator domain

A general graph approximation argument promotes compactness on a core to
the closed operator. Both the kinetic and full Hamiltonian graph norms
can be used for the three-dimensional Coulomb potential.
-/

@[expose] public section
noncomputable section

namespace QM.Coulomb.Compact

open QuantumMechanics SpaceDHilbertSpace Space MeasureTheory Filter Constants
open scoped SchwartzMap FourierTransform InnerProductSpace Topology

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Sequential compactness of B on sets bounded in the graph norm of A.
In a complete metric target, the Cauchy subsequence converges. -/
def RelativelyCompact (A B : X →ₗ.[ℂ] X) (hd : A.domain ≤ B.domain) : Prop :=
  ∀ (u : ℕ → A.domain) (R S : ℝ), (∀ n, ‖(u n : X)‖ ≤ R) → (∀ n, ‖A (u n)‖ ≤ S) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => B (Submodule.inclusion hd (u (φ n))))

variable [CompleteSpace X] {A B : X →ₗ.[ℂ] X}

/-- Approximate the nth vector in all three quantities at once. The graph
bound ensures convergence after applying B and hence allows the choice. -/
theorem diagonal_core (ha : A.IsClosable) (hb : B.IsClosed)
    {hd : A.domain ≤ B.domain} (hd' : A.closure.domain ≤ B.domain) {a b : ℝ}
    (hbound : ∀ v : A.domain, ‖B (Submodule.inclusion hd v)‖ ≤
      a * ‖A v‖ + b * ‖(v : X)‖)
    (u : ℕ → A.closure.domain) :
    ∃ v : ℕ → A.domain, (∀ n, ‖(v n : X)‖ ≤ ‖(u n : X)‖ + 1) ∧
      (∀ n, ‖A (v n)‖ ≤ ‖A.closure (u n)‖ + 1) ∧
      Tendsto (fun n => B (Submodule.inclusion hd (v n)) -
        B (Submodule.inclusion hd' (u n))) atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ v : A.domain, ‖(v : X)‖ ≤ ‖(u n : X)‖ + 1 ∧
      ‖A v‖ ≤ ‖A.closure (u n)‖ + 1 ∧
      ‖B (Submodule.inclusion hd v) - B (Submodule.inclusion hd' (u n))‖ ≤
        1 / ((n : ℝ) + 1) := by
    obtain ⟨w, hx, hy⟩ := graph_approximation ha (u n)
    obtain ⟨_, hz⟩ := relative_limit hb hd hbound hx hy
    obtain ⟨j, hj, hj', hj''⟩ := ((hx.norm.eventually_lt_const
      (lt_add_one _)).and ((hy.norm.eventually_lt_const (lt_add_one _)).and
      ((tendsto_iff_dist_tendsto_zero.mp hz).eventually_lt_const
        (by positivity : 0 < 1 / ((n : ℝ) + 1))))).exists
    rw [dist_eq_norm_sub] at hj''
    exact ⟨w j, hj.le, hj'.le, hj''.le⟩
  choose v h1 h2 h3 using h
  refine ⟨v, h1, h2, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) h3

theorem RelativelyCompact.closure {hd : A.domain ≤ B.domain} (hc : RelativelyCompact A B hd)
    (ha : A.IsClosable) (hb : B.IsClosed) (hd' : A.closure.domain ≤ B.domain) {a b : ℝ}
    (hbound : ∀ v : A.domain, ‖B (Submodule.inclusion hd v)‖ ≤
      a * ‖A v‖ + b * ‖(v : X)‖) :
    RelativelyCompact A.closure B hd' := by
  intro u R S hR hS
  obtain ⟨v, hx, hy, hz⟩ := diagonal_core ha hb hd' hbound u
  obtain ⟨φ, hφ, h⟩ := hc v (R + 1) (S + 1)
    (fun n => (hx n).trans (add_le_add (hR n) le_rfl))
    (fun n => (hy n).trans (add_le_add (hS n) le_rfl))
  obtain ⟨z, ht⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨φ, hφ, ?_⟩
  simpa only [Function.comp_def, sub_sub_cancel] using (ht.sub (hz.comp hφ.tendsto_atTop)).cauchySeq

end Abstract

variable (H : HydrogenAtom 3)

/-- Each vector of the kinetic closure lies in the Coulomb multiplication domain. -/
theorem domain_inclusion :
    H.kineticOperator.closure.domain ≤ H.potentialOperator.domain := by
  rw [← domain_eq_kinetic H]
  intro x hx
  obtain ⟨_, h, _⟩ := separate_terms H ⟨x, hx⟩
  exact h

theorem core_relative :
    RelativelyCompact H.kineticOperator H.potentialOperator (kinetic_le_potential H) := by
  intro u R S hR hS
  have h (n : ℕ) : ∃ f, schwartzIncl volume f = (u n : SpaceDHilbertSpace 3) := by
    exact (kinetic_domain H.toSpaceDQuantumSystem).le (u n).property
  choose f hf using h
  have hu (n : ℕ) : (⟨_, schwartz_kinetic H.toSpaceDQuantumSystem (f n)⟩ :
      H.kineticOperator.domain) = u n := Subtype.ext (hf n)
  obtain ⟨φ, hφ, hc⟩ := core_compact H f (B := R) (C := S)
    (fun n => by rw [hf]; exact hR n) (fun n => by rw [hu]; exact hS n)
  refine ⟨φ, hφ, ?_⟩
  have he (n) : coreV H (f n) = H.potentialOperator
      (Submodule.inclusion (kinetic_le_potential H) (u n)) :=
    congrArg H.potentialOperator (Subtype.ext (hf n))
  simpa only [he] using hc

def relativeConst : ℝ :=
  2 * (H.k ^ 2 + 1) / ((1 / 2) * coefficient H.toSpaceDQuantumSystem)

theorem relativeConst_pos : 0 < relativeConst H := by
  have := coefficient_pos H.toSpaceDQuantumSystem
  unfold relativeConst
  positivity

theorem core_bound (u : H.kineticOperator.domain) :
    ‖H.potentialOperator (Submodule.inclusion (kinetic_le_potential H) u)‖ ≤
    1 / 2 * ‖H.kineticOperator u‖ + relativeConst H * ‖(u : SpaceDHilbertSpace 3)‖ :=
  potential_relative_bound H (1 / 2) (by norm_num) _ u.property

/-- Relative compactness of multiplication by −k/|x| with respect to
the free kinetic energy on its full self-adjoint domain. -/
theorem relative_kinetic :
    RelativelyCompact H.kineticOperator.closure H.potentialOperator (domain_inclusion H) :=
  (core_relative H).closure (kinetic_essential _).isClosable (potential_closed H)
    (domain_inclusion H) (core_bound H)

theorem closure_bound (u : H.kineticOperator.closure.domain) :
    ‖H.potentialOperator (Submodule.inclusion (domain_inclusion H) u)‖ ≤
    1 / 2 * ‖H.kineticOperator.closure u‖ + relativeConst H * ‖(u : SpaceDHilbertSpace 3)‖ := by
  obtain ⟨v, hx, hy⟩ := graph_approximation (kinetic_essential _).isClosable u
  obtain ⟨_, hz⟩ := relative_limit (potential_closed H) (kinetic_le_potential H)
    (core_bound H) hx hy
  exact le_of_tendsto_of_tendsto' hz.norm
    ((hy.norm.const_mul (1 / 2)).add (hx.norm.const_mul (relativeConst H)))
    (fun n => core_bound H (v n))

/-- The free and potential terms on the domain of the closed Coulomb Hamiltonian. -/
def kineticPart (u : (hamiltonian H).domain) : SpaceDHilbertSpace 3 :=
  H.kineticOperator.closure (Submodule.inclusion (domain_eq_kinetic H).le u)

theorem potential_inclusion :
    (hamiltonian H).domain ≤ H.potentialOperator.domain :=
  (domain_eq_kinetic H).le.trans (domain_inclusion H)

def potentialPart (u : (hamiltonian H).domain) : SpaceDHilbertSpace 3 :=
  H.potentialOperator (Submodule.inclusion (potential_inclusion H) u)

theorem decompose (u : (hamiltonian H).domain) :
    hamiltonian H u = kineticPart H u + potentialPart H u := by
  obtain ⟨_, _, h⟩ := separate_terms H u
  exact h

theorem kineticPart_bound (u : (hamiltonian H).domain) :
    ‖kineticPart H u‖ ≤ 2 * (‖hamiltonian H u‖ +
      relativeConst H * ‖(u : SpaceDHilbertSpace 3)‖) := by
  have h : ‖potentialPart H u‖ ≤ 1 / 2 * ‖kineticPart H u‖ +
      relativeConst H * ‖(u : SpaceDHilbertSpace 3)‖ :=
    closure_bound H (Submodule.inclusion (domain_eq_kinetic H).le u)
  have hk : ‖kineticPart H u‖ ≤ ‖hamiltonian H u‖ + ‖potentialPart H u‖ := by
    have he : hamiltonian H u - potentialPart H u = kineticPart H u := by
      rw [decompose, add_sub_cancel_right]
    exact he ▸ norm_sub_le (hamiltonian H u) (potentialPart H u)
  linarith

/-- Relative compactness also holds in the full Coulomb graph norm. -/
theorem relative_hamiltonian :
    RelativelyCompact (hamiltonian H) H.potentialOperator (potential_inclusion H) := by
  intro u R S hR hS
  refine relative_kinetic H (fun n => Submodule.inclusion (domain_eq_kinetic H).le (u n))
    R (2 * (S + relativeConst H * R)) hR (fun n => ?_)
  exact (kineticPart_bound H (u n)).trans (mul_le_mul_of_nonneg_left (add_le_add (hS n)
    (mul_le_mul_of_nonneg_left (hR n) (relativeConst_pos H).le)) zero_le_two)

end QM.Coulomb.Compact

end
