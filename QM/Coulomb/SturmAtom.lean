module

public import QM.Coulomb.ScatteringSpectrum
public import QM.Coulomb.SturmDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The fixed-energy Coulomb family

Fix the particle mass and a negative energy. Vary only the coupling so that
each principal index in turn has this energy. These auxiliary Hamiltonians
share the closed kinetic operator, its domain and the radial decay parameter.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics Constants PhyslibAlpha.Hydrogen
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

/-- Change the Coulomb coupling while retaining the mass. -/
def recouple (k : ℝ) : HydrogenAtom 3 where
  m := H.m
  hm := H.hm
  potential := fun x => -k * ‖x‖⁻¹
  k := k
  coulomb_potential := rfl

@[simp] theorem recouple_self : recouple H H.k = H := by
  obtain ⟨⟨m, hm, v⟩, k, e⟩ := H
  change v = _ at e
  subst v
  rfl

theorem recouple_domain (k : ℝ) :
    (hamiltonian (recouple H k)).domain = (hamiltonian H).domain := by
  rw [domain_eq_kinetic, domain_eq_kinetic H]
  rfl

/-- The scale associated to a specified energy, with dimensions of inverse length. -/
def inverseLength (E : ℝ) : ℝ := Real.sqrt (-E / coefficient H.toSpaceDQuantumSystem)

variable {E : ℝ}

theorem inverseLength_pos (hE : E < 0) : 0 < inverseLength H E :=
  Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hE) (coefficient_pos _))

def sturmCoupling (E : ℝ) (n : ℕ) : ℝ :=
  2 * coefficient H.toSpaceDQuantumSystem * inverseLength H E * ((n : ℝ) + 1)

def sturmAtom (E : ℝ) (n : ℕ) : HydrogenAtom 3 :=
  recouple H (sturmCoupling H E n)

theorem sturm_positive (hE : E < 0) (n : ℕ) : 0 < (sturmAtom H E n).k := by
  have hc := coefficient_pos H.toSpaceDQuantumSystem
  have hs := inverseLength_pos H hE
  change 0 < sturmCoupling H E n
  unfold sturmCoupling
  positivity

theorem sturm_scale (hE : E < 0) (n : ℕ) :
    boundKappa (sturmAtom H E n) n = inverseLength H E := by
  have hℏ := ℏ_pos
  have hm := H.hm
  have hs := inverseLength_pos H hE
  rw [boundKappa, bohrRadius, HydrogenAtom.levelIndex_eq]
  change 1 / ((ℏ : ℝ) ^ 2 / (H.m * sturmCoupling H E n) *
    ((n : ℝ) + ((3 : ℕ) - (1 : ℝ)) / 2)) = _
  norm_num
  unfold sturmCoupling coefficient
  field_simp

theorem sturm_energy (hE : E < 0) (n : ℕ) : (sturmAtom H E n).energyLevel n = E := by
  have hc := coefficient_pos H.toSpaceDQuantumSystem
  have hs : inverseLength H E ^ 2 = -E / coefficient H.toSpaceDQuantumSystem :=
    Real.sq_sqrt (div_pos (neg_pos.mpr hE) hc).le
  rw [energy_formula, rydberg_coefficient]
  change -(sturmCoupling H E n ^ 2 / (4 * coefficient H.toSpaceDQuantumSystem)) /
      ((n : ℝ) + 1) ^ 2 = E
  unfold sturmCoupling
  rw [mul_pow, mul_pow, hs]
  field_simp
  ring

/-- Coincidence of couplings makes the two Hamiltonians identical. -/
theorem sturm_eq_self (n : ℕ) (he : sturmCoupling H E n = H.k) : sturmAtom H E n = H := by
  rw [sturmAtom, he, recouple_self]

theorem level_of_sturm_eq (hE : E < 0) (n : ℕ) (he : sturmCoupling H E n = H.k) :
    H.energyLevel n = E := by
  have h := sturm_energy H hE n
  rw [sturm_eq_self H n he] at h
  exact h

end QM.Coulomb
