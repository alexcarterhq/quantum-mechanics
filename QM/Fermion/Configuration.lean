module

public import QM.Fermion.Slater
public import Mathlib.Data.Finset.Sort

/-!
# Ordered configurations and the Slater amplitudes

For a sorted list of occupied modes the Fock amplitude is the determinant
of the corresponding orbital matrix. The first-quantized amplitude has an
additional 1/√(n!) because its configuration space retains the ordering
of particle labels. This section also fixes the relative phase of the two
representations for every orbital list.
-/

@[expose] public section
noncomputable section
namespace QM.Fermion

open scoped ComplexConjugate InnerProductSpace

variable {ι : Type*} [LinearOrder ι] {n : ℕ}

def sites (p : Fin n → ι) : Finset ι := Finset.univ.image p

theorem sites_succ (p : Fin (n + 1) → ι) :
    sites p = insert (p 0) (sites (fun i : Fin n => p i.succ)) := by
  ext i
  simp [sites, Fin.exists_fin_succ, eq_comm]

theorem sites_card (p : Fin n → ι) (hp : StrictMono p) : (sites p).card = n := by
  rw [sites, Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]

def localized (p : Fin n → ι) (j : Fin n) : ι → ℂ := Pi.single (p j) 1

variable [Fintype ι]

theorem slater_localized (p : Fin n → ι) (hp : StrictMono p) :
    slater (localized p) = ket (sites p) := by
  induction n with
  | zero => simp [sites, vacuum]
  | succ n ih =>
    let q : Fin n → ι := fun j => p j.succ
    have hq : StrictMono q := fun _ _ h => hp (Nat.succ_lt_succ h)
    have hmin : ∀ x ∈ sites q, p 0 < x := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hp (Nat.zero_lt_succ j.val)
    have hn : p 0 ∉ sites q := fun h => (lt_irrefl _ (hmin _ h))
    rw [slater_succ, sites_succ]
    change creator (Pi.single (p 0) 1) (slater (localized q)) = _
    rw [creator_single, ih q hq, create_of_notMem hn, sign_of_first hmin, one_smul]

theorem localized_overlap (p : Fin n → ι) (u : Fin n → ι → ℂ) :
    Identical.overlap (localized p) u = (Identical.orbitalMatrix u p).transpose := by
  apply Matrix.ext
  intro i j
  simp [Identical.overlap, localized, Identical.orbitalMatrix, Pi.single_apply]

/-- The complex coefficient of a strictly ordered configuration is the
unscaled Slater determinant. This equality determines the phase too. -/
theorem slater_amplitude (u : Fin n → ι → ℂ) (p : Fin n → ι) (hp : StrictMono p) :
    slater u (sites p) = Identical.alternating u p := by
  have h := slater_overlap (localized p) u
  rw [slater_localized p hp, ket, EuclideanSpace.inner_single_left, map_one, one_mul,
    localized_overlap, Matrix.det_transpose] at h
  exact h

theorem slater_sorted (u : Fin n → ι → ℂ) (s : Finset ι) (hs : s.card = n) :
    slater u s = Identical.alternating u (s.orderEmbOfFin hs) := by
  have h := slater_amplitude u _ (s.orderEmbOfFin hs).strictMono
  rwa [sites, Finset.image_orderEmbOfFin_univ] at h

theorem slater_first_quantized_amplitude (u : Fin n → ι → ℂ) (p : Fin n → ι)
    (hp : StrictMono p) :
    Identical.fermionState u p = (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * slater u (sites p) := by
  change Identical.normalizer (Fin n) * Identical.alternating u p = _
  rw [slater_amplitude u p hp, Identical.normalizer_factorial, Fintype.card_fin]

theorem slater_vanishes (u : Fin n → ι → ℂ) (s : Finset ι) (hs : s.card ≠ n) :
    slater u s = 0 := by
  have h := congrArg (fun v : Space ι => v s) (slater_number u)
  change number ι (slater u) s = ((n : ℂ) • slater u) s at h
  rw [number_apply, PiLp.smul_apply, smul_eq_mul] at h
  by_contra hn
  exact hs (Nat.cast_injective (mul_right_cancel₀ hn h))

theorem slater_overfilled (u : Fin n → ι → ℂ) (h : Fintype.card ι < n) : slater u = 0 := by
  apply PiLp.ext
  intro s
  exact slater_vanishes u s (s.card_le_univ.trans_lt h).ne

theorem slater_sector (u : Fin n → ι → ℂ) (k : Count ι) (hk : k.val = n) :
    sector k (slater u) = slater u := by
  apply PiLp.ext
  intro s
  rw [sector_apply]
  by_cases hs : s.card = n
  · rw [ite_eq_left (Fin.ext (hs.trans hk.symm) : count s = k)]
  · rw [slater_vanishes u s hs, ite_self]

end QM.Fermion
end
