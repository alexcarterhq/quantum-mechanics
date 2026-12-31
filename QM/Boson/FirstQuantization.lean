module

public import QM.Boson.Sector

/-!
# Equivalence with the symmetric subspace

A symmetric wavefunction is constant on each fiber of the occupation
map. Sampling one representative and undoing its multiplicity factor
produces a preimage. This gives a complex linear isometric equivalence,
including zero particles.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

omit [Fintype ι] in
theorem symmetric_same_occupancy {ψ : Ordered ι k} (hψ : ψ ∈ symmetricSector ι k)
    {p q : Fin k → ι} (he : occupancy p = occupancy q) : ψ p = ψ q := by
  obtain ⟨σ, rfl⟩ := (occupancy_permutation p q).mp he
  exact (hψ p σ).symm

/-- Read a value of the wavefunction at a representative of each fiber. -/
def sample (ψ : Ordered ι k) (n : Occupation ι) : ℂ :=
  if h : grade n = k then ψ (exists_occupancy n h).choose / factor k n else 0

theorem sample_at {ψ : Ordered ι k} (hψ : ψ ∈ symmetricSector ι k) (p : Fin k → ι) :
    sample ψ (occupancy p) = ψ p / factor k (occupancy p) := by
  rw [sample, dite_eq_left (grade_occupancy p), symmetric_same_occupancy hψ
    (exists_occupancy (occupancy p) (grade_occupancy p)).choose_spec]

def pack (ψ : Ordered ι k) : Space ι :=
  ∑ n ∈ Finset.univ.piAntidiag k, sample ψ n • ket n

theorem pack_mem (ψ : Ordered ι k) : pack ψ ∈ sector ι k :=
  (sector ι k).sum_mem fun n hn => (sector ι k).smul_mem _
    (ket_mem_sector (n := n) (Finset.mem_piAntidiag.mp hn).1)

theorem pack_apply (ψ : Ordered ι k) (n : Occupation ι) : pack ψ n = sample ψ n := by
  rw [pack, FunLike.coe_sum, Finset.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split
  next hn => rfl
  next hn =>
    have hne : grade n ≠ k := fun h => hn (Finset.mem_piAntidiag.mpr
      ⟨h, fun i _ => Finset.mem_univ i⟩)
    rw [sample, dite_eq_right hne]

theorem coordinates_pack {ψ : Ordered ι k} (hψ : ψ ∈ symmetricSector ι k) :
    coordinates ι k (pack ψ) = ψ := by
  ext p
  rw [coordinates_apply, pack_apply, sample_at hψ, mul_div_cancel₀ _ (factor_ne_zero _ _)]

theorem pack_coordinates {x : Space ι} (hx : x ∈ sector ι k) :
    pack (coordinates ι k x) = x := by
  apply lp.ext
  funext n
  rw [pack_apply, sample]
  split
  next h =>
    rw [coordinates_apply, (exists_occupancy n h).choose_spec,
      mul_div_cancel_left₀ _ (factor_ne_zero _ _)]
  next h => exact (hx n h).symm

theorem coordinates_norm {x : Space ι} (hx : x ∈ sector ι k) :
    ‖coordinates ι k x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    coordinates_inner hx hx]

def sectorMap (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    sector ι k →ₗᵢ[ℂ] symmetricSector ι k where
  toLinearMap := (((coordinates ι k).comp (sector ι k).subtype).codRestrict
    (symmetricSector ι k) (fun x => coordinates_mem x.val))
  norm_map' x := coordinates_norm x.property

theorem sectorMap_onto : Function.Surjective (sectorMap ι k) := fun ψ =>
  ⟨⟨pack ψ.val, pack_mem ψ.val⟩, Subtype.ext (coordinates_pack ψ.property)⟩

/-- Unitary identification of the full k-boson sector with symmetric
wavefunctions on ordered k-tuples. -/
def firstQuantization (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    sector ι k ≃ₗᵢ[ℂ] symmetricSector ι k :=
  LinearIsometryEquiv.ofSurjective (sectorMap ι k) sectorMap_onto

theorem firstQuantization_apply (x : sector ι k) :
    (firstQuantization ι k x).val = coordinates ι k x.val := rfl

theorem firstQuantization_inverse (ψ : symmetricSector ι k) :
    ((firstQuantization ι k).symm ψ).val = pack ψ.val := by
  have he : coordinates ι k ((firstQuantization ι k).symm ψ).val = ψ.val :=
    congrArg Subtype.val ((firstQuantization ι k).apply_symm_apply ψ)
  rw [← he, pack_coordinates ((firstQuantization ι k).symm ψ).property]

/-- One ordered coordinate carries its share of the full occupation weight. -/
theorem ordered_probability (x : sector ι k) (p : Fin k → ι) :
    ‖(firstQuantization ι k x).val p‖ ^ 2 =
      (multiplicity (occupancy p) / (k.factorial : ℝ)) * ‖x.val (occupancy p)‖ ^ 2 := by
  rw [firstQuantization_apply, coordinates_apply, norm_mul, mul_pow, factor_norm_sq]

end QM.Boson
end
