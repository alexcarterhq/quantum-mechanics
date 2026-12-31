module

public import QM.Fermion.Ladder

/-!
# Canonical anticommutation relations

The off-site relations follow from the sign picked up by toggling
an earlier mode. On site, the two nonvanishing products are complementary
occupation tests. The relations are operator identities on the entire space.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem ladder_square (i : ι) (b : Bool) : ladder i b * ladder i b = 0 := by
  apply op_ext
  intro s
  change ladder i b (ladder i b (ket s)) = 0
  cases b <;> cases h : filled i s <;> simp [ladder_ket, h]

theorem ladder_complement_ket (i : ι) (b : Bool) (s : Finset ι) :
    (ladder i b * ladder i (!b)) (ket s) = if filled i s = b then ket s else 0 := by
  change ladder i b (ladder i (!b) (ket s)) = _
  cases b <;> cases h : filled i s <;> simp [ladder_ket, h, smul_smul]

theorem ladder_exchange {i j : ι} (hij : i ≠ j) (b c : Bool) :
    ladder i b * ladder j c = -(ladder j c * ladder i b) := by
  apply op_ext
  intro s
  change ladder i b (ladder j c (ket s)) = -(ladder j c (ladder i b (ket s)))
  by_cases hi : filled i s = b
  · by_cases hj : filled j s = c <;> simp [ladder_ket, hi, hj, filled_toggle_other hij]
  by_cases hj : filled j s = c
  · simp [ladder_ket, hi, hj, filled_toggle_other hij.symm]
  rw [ladder_ket, ladder_ket i b s, ite_eq_right hj, ite_eq_right hi, map_smul, map_smul,
    ladder_ket, ladder_ket, filled_toggle_other hij, filled_toggle_other hij.symm,
    ite_eq_right hi, ite_eq_right hj, smul_smul, smul_smul, exchange_sign hij,
    toggle_commute i j, neg_smul]

/-- Same-mode and distinct-mode relations, including all four choices
of creation and annihilation. -/
theorem canonical (i j : ι) (b c : Bool) :
    ladder i b * ladder j c + ladder j c * ladder i b =
      if i = j ∧ b ≠ c then 1 else 0 := by
  by_cases h : i = j
  · subst j
    by_cases hb : b = c
    · subst c
      simp [ladder_square]
    have he : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    apply op_ext
    intro s
    cases b <;> cases hs : filled i s <;>
      simp [add_apply, mul_apply_eq_comp, ladder_ket, hs, smul_smul]
  · rw [ladder_exchange h, neg_add_cancel, ite_eq_right (by simp [h])]

theorem create_square (i : ι) : create i * create i = 0 := ladder_square i true

theorem annihilate_square (i : ι) : annihilate i * annihilate i = 0 := ladder_square i false

theorem car_create (i j : ι) : create i * create j + create j * create i = 0 := by
  simpa [create] using canonical i j true true

theorem car_annihilate (i j : ι) :
    annihilate i * annihilate j + annihilate j * annihilate i = 0 := by
  simpa [annihilate] using canonical i j false false

theorem car_mixed (i j : ι) :
    annihilate i * create j + create j * annihilate i = if i = j then 1 else 0 := by
  simpa [create, annihilate] using canonical i j false true

theorem exclusion (i : ι) (ψ : Space ι) : create i (create i ψ) = 0 := by
  change (create i * create i) ψ = 0
  rw [create_square]
  rfl

theorem exchange_pair (i j : ι) (ψ : Space ι) :
    create i (create j ψ) = -(create j (create i ψ)) := by
  have he := eq_neg_of_add_eq_zero_left (car_create i j)
  exact congrArg (fun A : Op ι => A ψ) he

def occupation (i : ι) : Op ι := create i * annihilate i

theorem occupation_ket (i : ι) (s : Finset ι) :
    occupation i (ket s) = if i ∈ s then ket s else 0 := by
  simpa [occupation, create, annihilate, filled] using ladder_complement_ket i true s

theorem vacancy (i : ι) : annihilate i * create i = 1 - occupation i := by
  apply eq_sub_of_add_eq
  simpa [occupation] using car_mixed i i

theorem occupation_projection (i : ι) : IsStarProjection (occupation i) := by
  rw [isStarProjection_iff']
  constructor
  · apply op_ext
    intro s
    by_cases h : i ∈ s <;> simp [mul_apply_eq_comp, occupation_ket, h]
  · rw [occupation, star_mul, star_create, star_annihilate]

theorem occupation_commute (i j : ι) : Commute (occupation i) (occupation j) := by
  apply op_ext
  intro s
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [mul_apply_eq_comp, occupation_ket, hi, hj]

theorem occupied_after_creation (i : ι) : occupation i * create i = create i := by
  rw [occupation, mul_assoc, vacancy, mul_sub, mul_one, occupation, ← mul_assoc, create_square,
    zero_mul, sub_zero]

theorem vacant_after_annihilation (i : ι) : occupation i * annihilate i = 0 := by
  rw [occupation, mul_assoc, annihilate_square, mul_zero]

end QM.Fermion
end
