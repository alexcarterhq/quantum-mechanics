module

public import QM.Fermion.Basis

/-!
# Creation and annihilation on occupation amplitudes

Each nonzero matrix column has one entry. Its sign comes from the lower
occupied modes. Transposing the matrix and conjugating exchanges creation
and annihilation because toggling i preserves its own prefix sign.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι]

def ladderMatrix (i : ι) (b : Bool) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun t s => if filled i s = b then 0 else if t = toggle i s then sign i s else 0

theorem ladderMatrix_adjoint (i : ι) (b : Bool) :
    (ladderMatrix i b).conjTranspose = ladderMatrix i (!b) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.conjTranspose_apply, ladderMatrix, ladderMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases h : s = toggle i t
  · subst s
    cases b <;> cases he : filled i t <;> simp [he]
  · have h' : t ≠ toggle i s := by
      rintro rfl
      exact h (toggle_twice i s).symm
    simp [h, h']

variable [Fintype ι]

/-- The Boolean parameter is the requested final occupation, true for creation. -/
def ladder (i : ι) (b : Bool) : Op ι :=
  (Matrix.toEuclideanCLM (n := Finset ι) (𝕜 := ℂ)) (ladderMatrix i b)

def create (i : ι) : Op ι := ladder i true

def annihilate (i : ι) : Op ι := ladder i false

theorem ladder_adjoint (i : ι) (b : Bool) : star (ladder i b) = ladder i (!b) := by
  rw [ladder, ladder, ← map_star, Matrix.star_eq_conjTranspose, ladderMatrix_adjoint]

@[simp] theorem star_create (i : ι) : star (create i) = annihilate i := ladder_adjoint i true

@[simp] theorem star_annihilate (i : ι) : star (annihilate i) = create i := ladder_adjoint i false

theorem adjoint_pairing (i : ι) (ψ φ : Space ι) :
    inner ℂ (create i ψ) φ = inner ℂ ψ (annihilate i φ) := by
  rw [← star_create, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem ladder_ket (i : ι) (b : Bool) (s : Finset ι) :
    ladder i b (ket s) = if filled i s = b then 0 else sign i s • ket (toggle i s) := by
  apply PiLp.ext
  intro t
  rw [ladder, matrix_ket, ladderMatrix, Matrix.of_apply]
  by_cases h : filled i s = b
  · simp [h]
  · by_cases ht : t = toggle i s <;> simp [h, ket_apply, ht]

theorem create_of_mem {i : ι} {s : Finset ι} (hi : i ∈ s) : create i (ket s) = 0 := by
  simp [create, ladder_ket, filled, hi]

theorem create_of_notMem {i : ι} {s : Finset ι} (hi : i ∉ s) :
    create i (ket s) = sign i s • ket (insert i s) := by
  simp [create, ladder_ket, filled, hi, toggle_notMem hi]

theorem annihilate_of_mem {i : ι} {s : Finset ι} (hi : i ∈ s) :
    annihilate i (ket s) = sign i s • ket (s.erase i) := by
  simp [annihilate, ladder_ket, filled, hi, toggle_mem hi]

theorem annihilate_of_notMem {i : ι} {s : Finset ι} (hi : i ∉ s) :
    annihilate i (ket s) = 0 := by
  simp [annihilate, ladder_ket, filled, hi]

@[simp] theorem create_vacuum (i : ι) : create i (vacuum ι) = ket {i} := by
  rw [vacuum, create_of_notMem (Finset.notMem_empty i), sign_empty, one_smul]
  rfl

@[simp] theorem annihilate_vacuum (i : ι) : annihilate i (vacuum ι) = 0 :=
  annihilate_of_notMem (Finset.notMem_empty i)

theorem annihilate_singleton (i j : ι) :
    annihilate i (ket {j}) = if i = j then vacuum ι else 0 := by
  by_cases h : i = j
  · subst j
    rw [annihilate_of_mem (Finset.mem_singleton_self _)]
    have hs : sign i {i} = 1 := by simpa using sign_insert (i := i) (Finset.notMem_empty i)
    simp [hs, vacuum]
  · rw [annihilate_of_notMem (by simpa using h), ite_eq_right h]

/-- A product of creators is applied right to left to the empty state. -/
def prepare (modes : List ι) : Space ι := modes.foldr (fun i ψ => create i ψ) (vacuum ι)

@[simp] theorem prepare_nil : prepare ([] : List ι) = vacuum ι := rfl

@[simp] theorem prepare_cons (i : ι) (l : List ι) :
    prepare (i :: l) = create i (prepare l) := rfl

omit [Fintype ι] in
theorem sign_of_first {i : ι} {s : Finset ι} (hi : ∀ j ∈ s, i < j) : sign i s = 1 := by
  have he : s.filter (· < i) = ∅ := by
    ext j
    rw [Finset.mem_filter, iff_false_intro (Finset.notMem_empty j), iff_false]
    exact fun h => (hi j h.1).not_gt h.2
  rw [sign, he, Finset.card_empty, pow_zero]

/-- Every basis ket is reached with positive phase by applying creators
in decreasing mode order. The list records the operator product. -/
theorem prepare_basis (s : Finset ι) :
    ∃ l : List ι, l.Pairwise (· < ·) ∧ l.toFinset = s ∧ prepare l = ket s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], by simp [vacuum]⟩
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    have hmin : ∀ j ∈ s.erase i, i < j := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (s.min'_le j hj) hne.symm
    obtain ⟨l, hl, he, hp⟩ := ih _ (Finset.erase_ssubset hi)
    refine ⟨i :: l, List.pairwise_cons.mpr ⟨?_, hl⟩, ?_, ?_⟩
    · intro j hj
      exact hmin j (he ▸ List.mem_toFinset.mpr hj)
    · rw [List.toFinset_cons, he, Finset.insert_erase hi]
    · rw [prepare_cons, hp, create_of_notMem (Finset.notMem_erase _ _),
        sign_of_first hmin, Finset.insert_erase hi, one_smul]

end QM.Fermion
end
