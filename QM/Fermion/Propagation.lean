module

public import QM.Fermion.OneBody

/-!
# Noninteracting fermions

Evolution under dΓ(A) transports every occupied orbital by the
one-particle propagator. Consequently the transition amplitude between
two ordered configurations is a minor of the one-particle propagator.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def orbitalEvolution (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ) (u : ι → ℂ) : ι → ℂ :=
  (Bounded.evolve h (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) t (WithLp.toLp 2 u)).ofLp

@[simp] theorem orbitalEvolution_zero (h : Hbar) (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    orbitalEvolution h A 0 u = u := by
  rw [orbitalEvolution, Bounded.evolve_zero]
  rfl

theorem orbitalEvolution_deriv (h : Hbar) (A : Matrix ι ι ℂ)
    (u : ι → ℂ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => orbitalEvolution h A s u i)
      ((-Complex.I / (h.val : ℂ)) * A.mulVec (orbitalEvolution h A t u) i) t := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (Bounded.evolve_solves h L (WithLp.toLp 2 u) t)

theorem creator_solution (h : Hbar) (A : Matrix ι ι ℂ)
    (u : ι → ℂ) {ψ : ℝ → Space ι} (hψ : Bounded.IsSolution h (dGamma A) ψ) :
    Bounded.IsSolution h (dGamma A) (fun t => creator (orbitalEvolution h A t u) (ψ t)) := by
  intro t
  have hc (i : ι) :
      HasDerivAt (fun s => create i (ψ s))
        ((-Complex.I / (h.val : ℂ)) • create i (dGamma A (ψ t))) t := by
    rw [← map_smul]
    exact ((create i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hψ t)
  rw [Bounded.generator, smul_apply, dGamma_creator, smul_add]
  simp only [creator_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum (A := fun i s => orbitalEvolution h A s u i • create i (ψ s))
  intro i _
  rw [smul_comm (-Complex.I / (h.val : ℂ)) (orbitalEvolution h A t u i),
    smul_smul (-Complex.I / (h.val : ℂ))]
  exact (orbitalEvolution_deriv h A u i t).smul (hc i)

theorem evolve_creator (h : Hbar) (A : Matrix ι ι ℂ) (u : ι → ℂ) (ψ : Space ι) (t : ℝ) :
    Bounded.evolve h (dGamma A) t (creator u ψ) =
      creator (orbitalEvolution h A t u) (Bounded.evolve h (dGamma A) t ψ) := by
  apply Bounded.evolve_eq_of_solution h _ _
    (creator_solution h A u (Bounded.evolve_solves h _ ψ))
  rw [orbitalEvolution_zero, Bounded.evolve_zero]
  rfl

theorem evolve_vacuum (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ) :
    Bounded.evolve h (dGamma A) t (vacuum ι) = vacuum ι := by
  apply Bounded.evolve_eq_of_solution h _ _ (ψ := fun _ => vacuum ι) _ rfl
  intro s
  rw [Bounded.generator, smul_apply, dGamma_vacuum, smul_zero]
  exact hasDerivAt_const s _

variable {n : ℕ}

theorem evolve_slater (h : Hbar) (A : Matrix ι ι ℂ) (u : Fin n → ι → ℂ) (t : ℝ) :
    Bounded.evolve h (dGamma A) t (slater u) =
      slater (fun j => orbitalEvolution h A t (u j)) := by
  induction n with
  | zero => exact evolve_vacuum h A t
  | succ n ih => rw [slater_succ, evolve_creator, ih, slater_succ]

/-- Each entry is a one-particle amplitude, from an initial site pⱼ
to a final site qᵢ. -/
def transitionBlock (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ)
    (q p : Fin n → ι) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => orbitalEvolution h A t (Pi.single (p j) 1) (q i)

theorem transition_amplitude (h : Hbar) (A : Matrix ι ι ℂ) (t : ℝ)
    {p q : Fin n → ι} (hp : StrictMono p) (hq : StrictMono q) :
    Bounded.evolve h (dGamma A) t (ket (sites p)) (sites q) =
      (transitionBlock h A t q p).det := by
  rw [← slater_localized p hp, evolve_slater, slater_amplitude _ _ hq,
    ← Matrix.det_transpose (transitionBlock h A t q p)]
  rfl

theorem transition_normalized (h : Hbar) {A : Matrix ι ι ℂ} (hA : IsSelfAdjoint A)
    (t : ℝ) (s : Finset ι) :
    ∑ r : Finset ι, ‖Bounded.evolve h (dGamma A) t (ket s) r‖ ^ 2 = 1 := by
  rw [← EuclideanSpace.norm_sq_eq, Bounded.norm_evolve h _ (dGamma_selfAdjoint hA), norm_ket,
    one_pow]

end QM.Fermion
end
