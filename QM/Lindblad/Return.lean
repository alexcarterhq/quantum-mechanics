module

public import QM.Lindblad.Semigroup
import Mathlib.Tactic.Linarith

/-!
# A survival-probability version of the semigroup theorem

For each pure preparation use a single two-outcome measurement.
Only convergence of its return probability to one at short positive
times is needed. The identity at zero follows from composition.
-/

@[expose] public section
noncomputable section
namespace QM.Lindblad

open NormedSpace Filter
open scoped Topology ComplexOrder Matrix Matrix.Norms.L2Operator

open scoped NNReal RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

def returnTest (ψ : Ket d) : POVM Bool d where
  mats b := if b then (MState.pure ψ).M else 1 - (MState.pure ψ).M
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr (MState.pure ψ).le_one
    exact (MState.pure ψ).nonneg
  normalized := by simp

theorem return_probability (ψ : Ket d) (ρ : MState d) :
    ((returnTest ψ).measure ρ true : ℝ) = ⟪ρ.M, (MState.pure ψ).M⟫ :=
  real_inner_comm _ _

theorem return_self (ψ : Ket d) :
    ((returnTest ψ).measure (MState.pure ψ) true : ℝ) = 1 := by
  rw [return_probability, ← MState.val_inner, MState.pure_inner, Braket.dot_self_eq_one,
    norm_one, one_pow]

theorem return_bound (ψ : Ket d) (ρ : MState d) :
    ‖ρ.M - (MState.pure ψ).M‖ ^ 2 ≤
      2 * (1 - ((returnTest ψ).measure ρ true : ℝ)) := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, return_probability]
  have he : ⟪ρ.M, ρ.M⟫ ≤ 1 := ρ.exp_val_le_one ρ.le_one
  have hp : ⟪(MState.pure ψ).M, (MState.pure ψ).M⟫ ≤ 1 :=
    (MState.pure ψ).exp_val_le_one (MState.pure ψ).le_one
  linarith

theorem return_iff {α : Type*} {l : Filter α} (ψ : Ket d) (ρ : α → MState d) :
    Tendsto (fun a => ((returnTest ψ).measure (ρ a) true : ℝ)) l (𝓝 1) ↔
    Tendsto ρ l (𝓝 (MState.pure ψ)) := by
  rw [MState.toMat_IsEmbedding.tendsto_nhds_iff]
  constructor
  · intro ht
    apply (tendsto_iff_norm_sub_tendsto_zero (E := HermitianMat d ℂ)
      (f := MState.M ∘ ρ) (b := (MState.pure ψ).M) (a := l)).mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun a => Real.le_sqrt_of_sq_le (return_bound ψ (ρ a))) ?_
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using
      ((ht.const_sub 1).const_mul 2).sqrt
  intro ht
  have hc := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (MState.pure ψ).M))
  simp_rw [return_probability]
  rw [← return_self ψ, return_probability]
  exact hc

def Returns (T : ℝ≥0 → CPTPMap d d) : Prop := ∀ ψ : Ket d,
  Tendsto (fun t => ((returnTest ψ).measure (T t (MState.pure ψ)) true : ℝ))
    (𝓝[>] 0) (𝓝 1)

theorem markov_iff_returns (T : ℝ≥0 → CPTPMap d d)
    (hadd : ∀ s t, T (s+t) = (T s).compose (T t)) :
    IsMarkov T ↔ Returns T := by
  constructor
  · intro h ψ
    exact (return_iff _ (fun t => T t (MState.pure ψ))).mpr
      ((h.continuous ψ).mono_left nhdsWithin_le_nhds)
  intro h
  have hp (ψ : Ket d) : Tendsto (fun t => T t (MState.pure ψ)) (𝓝[>] 0)
      (𝓝 (MState.pure ψ)) :=
    (return_iff _ (fun t => T t (MState.pure ψ))).mp (h ψ)
  let F : ℝ≥0 → Super d := fun t => (T t).map.toContinuousLinearMap
  have ht : Tendsto F (𝓝[>] 0) (𝓝 1) :=
    Continuity.pure_limit_iff.mpr fun ψ => state_limit_iff.mp (hp ψ)
  have hz : F 0 = 1 := by
    have he := ht.mul_const (F 0)
    rw [one_mul] at he
    refine tendsto_nhds_unique (he.congr (f₂ := F) ?_) ht
    intro t
    change ((T t).compose (T 0)).map.toContinuousLinearMap = (T t).map.toContinuousLinearMap
    rw [← hadd, add_zero]
  have h₀ : T 0 = CPTPMap.id := by
    apply CPTPMap.ext
    exact congrArg ContinuousLinearMap.toLinearMap hz
  refine ⟨h₀, hadd, fun ψ => ?_⟩
  have ha : Set.univ = insert (0:ℝ≥0) (Set.Ioi 0) := by
    rw [Set.insert_Ioi]
    ext t
    simp
  rw [← nhdsWithin_univ (0:ℝ≥0), ha, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, hp ψ⟩
  have he := tendsto_pure_nhds (fun t => T t (MState.pure ψ)) 0
  simp only [h₀, CPTPMap.id_MState] at he
  exact he

theorem returns_iff_lindblad [Nonempty d] (hbar : Hbar) (T : ℝ≥0 → CPTPMap d d)
    (hadd : ∀ s t, T (s+t) = (T s).compose (T t)) :
    Returns T ↔
      ∃ M : Model d (d × d), M.hbar = hbar ∧ Structure.Traceless M ∧ M.channel = T := by
  rw [← markov_iff_returns T hadd, semigroup_iff_lindblad hbar]

end QM.Lindblad
end
