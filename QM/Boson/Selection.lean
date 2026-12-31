module

public import QM.Boson.Covariance
public import QM.Boson.Representation
public import QM.Boson.CoherentFlow

/-!
# Selection rules and normalization of the permanent formula

Isometric networks preserve the full total-count distribution. In a
fixed input column the normalized permanents sum in squared modulus to
one over distinct output occupations. Coherent inputs transform exactly
by the one-body matrix, including rectangular mode embeddings.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open scoped Classical in
theorem numberEvent_ket {s : Set ℝ} (hs : MeasurableSet s) (n : Occupation ι) :
    numberEvent ι s (ket n) = if (grade n : ℝ) ∈ s then ket n else 0 := by
  apply lp.ext
  funext m
  rw [numberEvent_apply hs]
  by_cases he : n = m
  · subst m
    split <;> simp_all
  by_cases hn : (grade n : ℝ) ∈ s <;> simp [he, hn]

variable [DecidableEq ι] [DecidableEq κ] {A : Matrix κ ι ℂ}

/-- Different total particle numbers have identically zero transition amplitude. -/
theorem gamma_selection (hA : Aᴴ * A = 1) {n : Occupation ι} {m : Occupation κ}
    (hne : grade m ≠ grade n) : gamma hA (ket n) m = 0 := by
  have he := (gamma_number hA).action ⟨ket n, diagonal_ket_mem _ _⟩
  rw [number_ket, map_smul] at he
  have hw := congrArg (fun x : Space κ => x m) he
  change number κ _ m = (grade n : ℂ) * gamma hA (ket n) m at hw
  rw [number_apply] at hw
  by_contra hn
  exact hne (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hn hw))

theorem gamma_event (hA : Aᴴ * A = 1) {s : Set ℝ} (hs : MeasurableSet s) (x : Space ι) :
    numberEvent κ s (gamma hA x) = gamma hA (numberEvent ι s x) := by
  classical
  refine congrFun (continuous_ext ((numberEvent κ s).continuous.comp (gamma hA).continuous)
    ((gamma hA).continuous.comp (numberEvent ι s).continuous) ?_) x
  intro y
  change numberEvent κ s (gamma hA y.val) = gamma hA (numberEvent ι s y.val)
  induction y using core_induction with
  | he n =>
    rw [coe_e, numberEvent_ket hs]
    apply lp.ext
    funext m
    rw [numberEvent_apply hs]
    by_cases he : grade m = grade n
    · rw [he]
      split <;> simp
    split <;> split_ifs <;> simp [gamma_selection hA he]
  | hz => simp
  | ha u v hu hv => simp only [Submodule.coe_add, map_add, hu, hv]
  | hs c u hu => simp only [Submodule.coe_smul, map_smul, hu]

theorem gamma_count_law (hA : Aᴴ * A = 1) {s : Set ℝ} (hs : MeasurableSet s)
    (x : Space ι) :
    Projective.weight (numberEvent κ s) (gamma hA x) =
      Projective.weight (numberEvent ι s) x := by
  rw [Projective.weight, Projective.weight, gamma_event hA hs, LinearIsometry.norm_map]

/-- Repeated rows and columns for actual occupations, independent of any
external bookkeeping of the particle labels. -/
def repeated (A : Matrix κ ι ℂ) (m : Occupation κ) (n : Occupation ι)
    (h : grade m = grade n) : Matrix (Fin (grade n)) (Fin (grade n)) ℂ :=
  A.submatrix (exists_occupancy m h).choose (exists_occupancy n rfl).choose

/-- The normalized permanent Born weight, with the selection rule included. -/
def transitionWeight (A : Matrix κ ι ℂ) (m : Occupation κ) (n : Occupation ι) : ℝ :=
  if h : grade m = grade n then
    ‖(repeated A m n h).permanent‖ ^ 2 / ((multiplicity m : ℝ) * multiplicity n)
  else 0

theorem gamma_probability (hA : Aᴴ * A = 1) (m : Occupation κ) (n : Occupation ι) :
    ‖gamma hA (ket n) m‖ ^ 2 = transitionWeight A m n := by
  unfold transitionWeight
  split
  next h =>
    have he := permanent_probability hA (exists_occupancy m h).choose
      (exists_occupancy n rfl).choose
    rw [(exists_occupancy m h).choose_spec, (exists_occupancy n rfl).choose_spec] at he
    exact he
  next h => simp [gamma_selection hA h]

/-- Sum over distinct occupations. Each set of permutations of the same
output list is counted once. -/
theorem permanent_normalized (hA : Aᴴ * A = 1) (n : Occupation ι) :
    ∑ m ∈ Finset.univ.piAntidiag (grade n), transitionWeight A m n = 1 := by
  simp only [← gamma_probability hA]
  rw [← number_probability, gamma_count_law hA (measurableSet_singleton _),
    Projective.weight, numberEvent_ket (measurableSet_singleton _)]
  simp

theorem gamma_power (hA : Aᴴ * A = 1) (u : ι → ℂ) (k : ℕ) :
    gamma hA (powerState u k : Space ι) = (powerState (A.mulVec u) k : Space κ) := by
  rw [powerState, gamma_prepare, List.map_replicate, powerState]

theorem gamma_intensity (hA : Aᴴ * A = 1) (u : ι → ℂ) :
    totalIntensity (A.mulVec u) = totalIntensity u := by
  have he := congrArg (fun x : Space κ => ‖x‖ ^ 2) (gamma_power hA u 1)
  simpa [norm_power_sq] using he.symm

theorem gamma_coherent (hA : Aᴴ * A = 1) (α : ι → ℂ) :
    gamma hA (coherent α) = coherent (A.mulVec α) := by
  apply sector_ext
  intro k
  rw [gamma_event hA (measurableSet_singleton _), coherent_sector, coherent_sector,
    map_smul, gamma_power hA, coherent_vacuum, coherent_vacuum, gamma_intensity hA]

end QM.Boson
end
