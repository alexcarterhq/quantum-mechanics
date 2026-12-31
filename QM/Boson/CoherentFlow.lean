module

public import QM.Boson.Condensate

/-!
# Characterization and exact evolution of coherent vectors

The joint eigenspace at each annihilation label is one dimensional.
The phase convention with a positive vacuum amplitude makes evolution
under a Hermitian one-body lift exact, including the overall phase.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Simultaneous eigen-equations, including all the domain conditions.
The zero solution is allowed for the eigenspace characterization. -/
def JointEquations (α : ι → ℂ) (x : Space ι) : Prop :=
  ∀ i, ∃ hx : x ∈ (annihilation i).domain, annihilation i ⟨x, hx⟩ = α i • x

theorem JointEquations.step {α : ι → ℂ} {x : Space ι} (hx : JointEquations α x)
    (i : ι) (n : Occupation ι) :
    root (n i + 1) * x (up i n) = α i * x n := by
  obtain ⟨hi, he⟩ := hx i
  rw [← show annihilation i ⟨x, hi⟩ n = root (n i + 1) * x (up i n) from
    annihilation_apply i _ _, he]
  rfl

theorem JointEquations.vacuum_determines {α : ι → ℂ} {x : Space ι}
    (hx : JointEquations α x) :
    x = (x 0 / coherent α 0) • coherent α := by
  apply lp.ext
  funext n
  change x n = x 0 / coherent α 0 * coherent α n
  induction n using occupation_induction with
  | hz => exact (div_mul_cancel₀ _ (coherent_vacuum_ne_zero α)).symm
  | hu i m ih =>
    have hn : root (m i + 1) ≠ 0 := by rw [root_succ]; exact Coherent.step_ne_zero _
    apply mul_left_cancel₀ hn
    rw [hx.step, ih, mul_left_comm (root (m i + 1)), coherent_step, mul_left_comm]

theorem joint_equations_iff (α : ι → ℂ) (x : Space ι) :
    JointEquations α x ↔ ∃ c : ℂ, x = c • coherent α := by
  constructor
  · exact fun hx => ⟨_, hx.vacuum_determines⟩
  rintro ⟨c, rfl⟩ i
  have hi := coherent_mem_annihilation α i
  refine ⟨(annihilation i).domain.smul_mem c hi, ?_⟩
  apply lp.ext
  funext n
  rw [annihilation_apply]
  change root (n i + 1) * (c * coherent α (up i n)) = α i * (c * coherent α n)
  rw [mul_left_comm, coherent_step, mul_left_comm]

theorem joint_eigenstate_iff (α : ι → ℂ) (x : Space ι) :
    JointEquations α x ∧ ‖x‖ = 1 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • coherent α := by
  rw [joint_equations_iff]
  constructor
  · rintro ⟨⟨c, rfl⟩, hx⟩
    exact ⟨c, by simpa [norm_smul] using hx, rfl⟩
  rintro ⟨c, hc, rfl⟩
  exact ⟨⟨c, rfl⟩, by simp [norm_smul, hc]⟩

variable {A : Matrix ι ι ℂ}

theorem orbital_intensity (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (u : ι → ℂ) :
    totalIntensity (orbitalEvolution h A t u) = totalIntensity u := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hL : IsSelfAdjoint L :=
    IsSelfAdjoint.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) hA
  have he := congrArg (fun r : ℝ => r ^ 2) (Bounded.norm_evolve h L hL t (WithLp.toLp 2 u))
  simp only [EuclideanSpace.norm_sq_eq] at he
  exact he

omit [DecidableEq ι] in
theorem sector_ext {x y : Space ι}
    (he : ∀ k : ℕ, numberEvent ι {(k : ℝ)} x = numberEvent ι {(k : ℝ)} y) : x = y := by
  apply lp.ext
  funext n
  have hw := congrArg (fun z : Space ι => z n) (he (grade n))
  simpa only [numberEvent_apply (measurableSet_singleton _), Set.mem_singleton_iff,
    ite_true] using hw

/-- Exact coherent covariance of the unbounded many-particle dynamics. -/
theorem evolve_coherent (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (α : ι → ℂ) :
    Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (coherent α) =
      coherent (orbitalEvolution h A t α) := by
  apply sector_ext
  intro k
  rw [dGamma_number_event hA h t _ (measurableSet_singleton _), coherent_sector,
    coherent_sector, map_smul, evolve_power hA, coherent_vacuum, coherent_vacuum,
    orbital_intensity hA]

theorem coherent_output_law (hA : A.IsHermitian) (h : Hbar) (t : ℝ) (α : ι → ℂ)
    (n : Occupation ι) :
    ‖Spectral.evolve (dGamma A) (dGamma_selfAdjoint hA) h t (coherent α) n‖ ^ 2 =
      ∏ i, Coherent.poisson (orbitalEvolution h A t α i) (n i) := by
  rw [evolve_coherent hA, coherent_poisson]

end QM.Boson
end
