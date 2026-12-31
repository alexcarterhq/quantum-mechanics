module

public import QM.WaveOperators.SturmProfile
import Mathlib.Tactic.Positivity

/-!
# A cyclic vector in each angular channel

The Laguerre polynomials are triangular relative to radial monomials.
The constant weighted radial profile generates all higher powers by
iteration of the interacting resolvent. The same closed subspace is
invariant under the free resolvent. Distinct angular polynomials need
not be orthogonal to one another for this argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set PhyslibAlpha QuantumMechanics SpaceDHilbertSpace PhyslibAlpha.Hydrogen QM.Coulomb
open scoped InnerProductSpace

namespace QM.WaveOperators.Dollard.PartialWave

local notation "H" => SpaceDHilbertSpace 3
variable (A : HydrogenAtom 3) {l : ℕ} (P : harmonicSubmodule 3 l)
local notation "T" => Coulomb.hamiltonian A
local notation "K" => Particle.free (particle A) 3

/-- One angular channel, allowing all radial indices. -/
def space : Submodule ℂ H :=
  (Submodule.span ℂ (range (weighted A P))).topologicalClosure

theorem closed : IsClosed (space A P : Set H) := Submodule.isClosed_topologicalClosure _

theorem weighted_mem (n : ℕ) : weighted A P n ∈ space A P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

private theorem shape_mem (M : Submodule ℝ (Space 3 → ℝ)) (n : ℕ)
    (h : ∀ i, i ≤ n → radialPower (κ A) i P ∈ M) : shape A P n ∈ M := by
  unfold shape
  rw [radial_triangular]
  exact M.sum_mem fun i hi => M.smul_mem _ (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

private theorem leading (M : Submodule ℝ (Space 3 → ℝ)) (n : ℕ) (hn : shape A P n ∈ M)
    (h : ∀ i, i < n → radialPower (κ A) i P ∈ M) : radialPower (κ A) n P ∈ M := by
  have ha : laguerreCoeff n (2*l+3-2) n * (2 * κ A) ^ n ≠ 0 := by
    have hk := κ_pos A
    simp only [laguerreCoeff, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (by positivity)
  unfold shape at hn
  rw [radial_triangular, Finset.sum_range_succ] at hn
  apply (M.smul_mem_iff ha).mp
  exact (M.add_mem_iff_right (M.sum_mem fun i hi => M.smul_mem _ (h i
    (Finset.mem_range.mp hi)))).mp hn

theorem powers (n : ℕ) :
    radialPower (κ A) n P ∈ represented (space A P) radialWeight :=
  radialPower_mem (κ_pos A) (represented (space A P) radialWeight) (2*l+3-2) P.val
    (fun i => (weighted_iff A P _ _).mp (weighted_mem A P i)) n

theorem orbital_mem (n : ℕ) : orbital A P n ∈ space A P :=
  (orbital_iff A P _ n).mpr (shape_mem A P _ n fun i _ =>
    (radial_succ _ _ _ _).mp (powers A P (i+1)))

private theorem invariant_of_weighted (B : H →ₗ[ℂ] H) (hs : B.IsSymmetric)
    (h : ∀ n, B (weighted A P n) ∈ space A P) {x : H} (hx : x ∈ space A P) :
    B x ∈ space A P := by
  have hle : space A P ≤ (space A P).comap B := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((closed A P).preimage hs.continuous)
    rintro _ ⟨n,rfl⟩
    exact h n
  exact hle hx

theorem invariant (x : H) (hx : x ∈ space A P) :
    (T).resolventLM (anchor A : ℂ) x ∈ space A P :=
  invariant_of_weighted A P _ (Channel.resolvent_symmetric T (closure_self_adjoint A)
    (anchor_resolvent A)) (fun n => (resolvent_mem_iff A P _ n).mpr (orbital_mem A P n)) hx

theorem free_invariant (x : H) (hx : x ∈ space A P) :
    (K).resolventLM (anchor A : ℂ) x ∈ space A P :=
  invariant_of_weighted A P _ (Channel.resolvent_symmetric K
    ((particle A).free_selfAdjoint 3) (anchor_free A))
    (fun n => (free_resolvent_mem_iff A P _ n).mpr (orbital_mem A P n)) hx

/-- No orthogonalization of angular polynomials is required. -/
theorem cyclic_of_step (L : Submodule ℂ H) (hc : IsClosed (L : Set H))
    (hz : weighted A P 0 ∈ L) (step : ∀ n, weighted A P n ∈ L → orbital A P n ∈ L) :
    space A P ≤ L := by
  have hp (n : ℕ) : radialPower (κ A) n P ∈ represented L radialWeight := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact leading A P _ 0 ((weighted_iff A P _ 0).mp hz) ih
      | succ n =>
        apply (radial_succ L (κ A) P n).mpr
        apply leading A P _ n
        · apply (orbital_iff A P _ n).mp
          apply step
          apply (weighted_iff A P _ n).mpr
          exact shape_mem A P _ n fun i hi => ih i (Nat.lt_succ_of_le hi)
        · intro i hi
          exact (radial_succ _ _ _ _).mp (ih (i+1) (Nat.succ_lt_succ hi))
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨n,rfl⟩
  exact (weighted_iff A P _ n).mpr (shape_mem A P _ n fun i _ => hp i)

theorem cyclic : space A P ≤ Spectral.resolventSpan T (anchor A) (weighted A P 0) := by
  apply cyclic_of_step A P _ (Channel.span_closed _ _ _) (Channel.mem_span _ _ _)
  intro n hn
  exact (resolvent_mem_iff A P _ n).mp
    (Channel.span_invariant T (closure_self_adjoint A) (anchor_resolvent A) _ hn)

theorem free_cyclic : space A P ≤ Spectral.resolventSpan K (anchor A) (weighted A P 0) := by
  apply cyclic_of_step A P _ (Channel.span_closed _ _ _) (Channel.mem_span _ _ _)
  intro n hn
  exact (free_resolvent_mem_iff A P _ n).mp
    (Channel.span_invariant K ((particle A).free_selfAdjoint 3) (anchor_free A) _ hn)

theorem wave_mem (d : Direction) {x : H} (hx : x ∈ space A P) : wave A d x ∈ space A P :=
  wave_preserves A d (anchor_resolvent A) (anchor_free A) (closed A P)
    (invariant A P) (free_invariant A P) hx

theorem event_mem {B : Set ℝ} (hb : MeasurableSet B) {x : H} (hx : x ∈ space A P) :
    energyFilter A B x ∈ space A P :=
  Channel.event_mem T (closure_self_adjoint A) (anchor_resolvent A) (closed A P)
    (invariant A P) hb hx

end QM.WaveOperators.Dollard.PartialWave
