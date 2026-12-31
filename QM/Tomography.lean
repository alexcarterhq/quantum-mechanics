module

public import QM.Spin.Rotation
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-setting Stern–Gerlach tomography

The frequencies are exact positive-outcome probabilities on identically prepared
copies. The Pauli Y convention agrees with QM.Spin. A density matrix has trace
one and is positive semidefinite in the sense of Mathlib.
-/

@[expose] public section
noncomputable section
namespace QM.Tomography

open scoped ComplexOrder ComplexConjugate InnerProductSpace
open Complex (I)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Three Cartesian coordinates, also used for the three probabilities in X,Y,Z order. -/
@[ext] structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

def radiusSq (b : Triple) : ℝ := b.x ^ 2 + b.y ^ 2 + b.z ^ 2

def dot (a b : Triple) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z

def xAxis : Triple := ⟨1, 0, 0⟩
def yAxis : Triple := ⟨0, 1, 0⟩
def zAxis : Triple := ⟨0, 0, 1⟩

@[simp] theorem radiusSq_xAxis : radiusSq xAxis = 1 := by norm_num [xAxis, radiusSq]
@[simp] theorem radiusSq_yAxis : radiusSq yAxis = 1 := by norm_num [yAxis, radiusSq]
@[simp] theorem radiusSq_zAxis : radiusSq zAxis = 1 := by norm_num [zAxis, radiusSq]

/-- The trace-one Hermitian matrix (I + b · σ)/2. -/
def density (b : Triple) : Mat :=
  !![(1 + (b.z : ℂ)) / 2, ((b.x : ℂ) - I * b.y) / 2;
     ((b.x : ℂ) + I * b.y) / 2, (1 - (b.z : ℂ)) / 2]

def IsDensity (ρ : Mat) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

theorem density_hermitian (b : Triple) : (density b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [density, sub_eq_add_neg]

@[simp] theorem density_trace (b : Triple) : (density b).trace = 1 := by
  rw [Matrix.trace_fin_two]
  simp [density]
  ring

theorem density_det (b : Triple) :
    (density b).det = (((1 - radiusSq b) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp [density, radiusSq, sq] <;> ring

/-- Cayley–Hamilton in dimension two and trace one. -/
theorem density_square (b : Triple) :
    density b * density b + (density b).det • (1 : Mat) = density b := by
  rw [Matrix.det_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [density] <;> ring

/-- The determinant gives necessity. For sufficiency the matrix is a sum of
its own adjoint square and a nonnegative multiple of the identity. -/
theorem density_posSemidef_iff (b : Triple) :
    (density b).PosSemidef ↔ radiusSq b ≤ 1 := by
  constructor
  · intro h
    have hd := h.det_nonneg
    rw [density_det, Complex.zero_le_real] at hd
    linarith
  · intro h
    have hd : 0 ≤ (density b).det := by
      rw [density_det, Complex.zero_le_real]
      linarith
    have hp := Matrix.posSemidef_conjTranspose_mul_self (density b)
    rw [(density_hermitian b).eq] at hp
    exact density_square b ▸ hp.add (Matrix.PosSemidef.one.smul hd)

theorem bloch_ball (b : Triple) : IsDensity (density b) ↔ radiusSq b ≤ 1 := by
  simp [IsDensity, density_posSemidef_iff]

theorem density_isProjection (b : Triple) (hb : radiusSq b = 1) :
    IsStarProjection (density b) := by
  have h := density_square b
  rw [density_det, hb, sub_self, zero_div, Complex.ofReal_zero, zero_smul, add_zero] at h
  exact isStarProjection_iff'.mpr ⟨h, (density_hermitian b).star_eq⟩

/-- The imaginary part of the lower off-diagonal entry fixes the sign of Y. -/
def coordinates (ρ : Mat) : Triple :=
  ⟨2 * (ρ 1 0).re, 2 * (ρ 1 0).im, 2 * (ρ 0 0).re - 1⟩

@[simp] theorem coordinates_density (b : Triple) : coordinates (density b) = b := by
  ext <;> simp [coordinates, density] <;> ring

theorem density_coordinates {ρ : Mat} (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    density (coordinates ρ) = ρ := by
  have h₀ : (ρ 0 0).im = 0 := by
    have h := congrArg Complex.im (hρ.apply 0 0)
    simp at h
    linarith
  have hu : ρ 0 1 = conj (ρ 1 0) := (hρ.apply 0 1).symm
  rw [Matrix.trace_fin_two] at ht
  have hd : ρ 1 1 = 1 - ρ 0 0 := eq_sub_of_add_eq (by rw [add_comm, ht])
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [density, coordinates, hu, hd, h₀] <;> ring

theorem IsDensity.reconstruct {ρ : Mat} (hρ : IsDensity ρ) : density (coordinates ρ) = ρ :=
  density_coordinates hρ.1.isHermitian hρ.2

theorem IsDensity.in_ball {ρ : Mat} (hρ : IsDensity ρ) : radiusSq (coordinates ρ) ≤ 1 :=
  (bloch_ball _).mp (by rw [hρ.reconstruct]; exact hρ)

/-! ## Exact probabilities and inversion -/

/-- For unit n, density n is the projector onto spin up along n. -/
def born (ρ : Mat) (n : Triple) : ℝ := ((density n * ρ).trace).re

theorem born_density (b n : Triple) : born (density b) n = (1 + dot n b) / 2 := by
  rw [born, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, density, dot]
  ring

theorem born_eq {ρ : Mat} (hρ : IsDensity ρ) (n : Triple) :
    born ρ n = (1 + dot n (coordinates ρ)) / 2 := by
  simpa only [hρ.reconstruct] using born_density (coordinates ρ) n

theorem born_mem {ρ : Mat} (hρ : IsDensity ρ) {n : Triple} (hn : radiusSq n = 1) :
    born ρ n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [born_eq hρ]
  have hb := hρ.in_ball
  generalize coordinates ρ = b at *
  unfold radiusSq at hn hb
  unfold dot
  constructor
  · nlinarith [sq_nonneg (n.x + b.x), sq_nonneg (n.y + b.y), sq_nonneg (n.z + b.z)]
  · nlinarith [sq_nonneg (n.x - b.x), sq_nonneg (n.y - b.y), sq_nonneg (n.z - b.z)]

def frequencies (ρ : Mat) : Triple := ⟨born ρ xAxis, born ρ yAxis, born ρ zAxis⟩

/-- Convert positive-outcome probabilities to means of the ±1 outcomes. -/
def centered (p : Triple) : Triple := ⟨2 * p.x - 1, 2 * p.y - 1, 2 * p.z - 1⟩

def reconstruct (p : Triple) : Mat := density (centered p)

theorem centered_frequencies {ρ : Mat} (hρ : IsDensity ρ) :
    centered (frequencies ρ) = coordinates ρ := by
  ext <;> simp [centered, frequencies, born_eq hρ, dot, xAxis, yAxis, zAxis] <;> ring

theorem reconstruct_frequencies {ρ : Mat} (hρ : IsDensity ρ) :
    reconstruct (frequencies ρ) = ρ := by
  rw [reconstruct, centered_frequencies hρ, hρ.reconstruct]

@[simp] theorem frequencies_reconstruct (p : Triple) : frequencies (reconstruct p) = p := by
  ext <;> simp [reconstruct, centered, frequencies, born_density, dot, xAxis, yAxis, zAxis]

theorem frequencies_injective {ρ σ : Mat} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (h : frequencies ρ = frequencies σ) : ρ = σ :=
  hρ.reconstruct.symm.trans (by
    rw [← centered_frequencies hρ, h, centered_frequencies hσ, hσ.reconstruct])

/-- Exact feasibility and uniqueness. Three individually valid probabilities
may nevertheless fail this joint condition. -/
theorem mixed_data_iff (p : Triple) :
    (∃! ρ, IsDensity ρ ∧ frequencies ρ = p) ↔ radiusSq (centered p) ≤ 1 := by
  constructor
  · rintro ⟨ρ, ⟨hρ, rfl⟩, _⟩
    rw [centered_frequencies hρ]
    exact hρ.in_ball
  · intro h
    refine ⟨reconstruct p, ⟨(bloch_ball _).mpr h, frequencies_reconstruct p⟩, ?_⟩
    rintro σ ⟨hσ, hs⟩
    rw [← hs, reconstruct_frequencies hσ]

/-! ## Rays and Stern–Gerlach projectors -/

local notation "asOp" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

def ket (v : Spin.Space) : Mat := Matrix.vecMulVec v.ofLp (star v.ofLp)

theorem ket_apply (v : Spin.Space) (i j : Fin 2) : ket v i j = v i * conj (v j) := rfl

theorem trace_mul_ket (M : Mat) (v : Spin.Space) :
    (M * ket v).trace = ⟪v, asOp M v⟫_ℂ := by
  rw [ket, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM,
    Pi.star_apply, Complex.star_def]

theorem ket_trace (v : Spin.Space) : (ket v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h := trace_mul_ket (1 : Mat) v
  rw [one_mul, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  rw [h, Complex.ofReal_pow]
  rfl

theorem ket_isDensity {v : Spin.Space} (hv : ‖v‖ = 1) : IsDensity (ket v) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star v.ofLp, by rw [ket_trace, hv]; simp⟩

theorem ket_det (v : Spin.Space) : (ket v).det = 0 := by
  simp only [Matrix.det_fin_two, ket_apply]
  ring

theorem ket_phase (v : Spin.Space) {c : ℂ} (hc : ‖c‖ = 1) : ket (c • v) = ket v := by
  apply Matrix.ext
  intro i j
  simp only [ket_apply, PiLp.smul_apply, smul_eq_mul, map_mul]
  calc
    _ = c * conj c * (v i * conj (v j)) := by ring
    _ = _ := by rw [Complex.mul_conj, ← Complex.sq_norm, hc]; simp

/-- The rank-one density matrix identifies precisely the global phase freedom. -/
theorem ket_eq_iff {u v : Spin.Space} (hu : ‖u‖ = 1) :
    ket u = ket v ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hn
      have hz : u = 0 := PiLp.ext fun i => hn i
      rw [hz, norm_zero] at hu
      exact zero_ne_one hu
    have hc (j : Fin 2) : u j * conj (u i) = v j * conj (v i) :=
      congrArg (fun M : Mat => M j i) h
    have hnorm : ‖u i‖ = ‖v i‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [sq, norm_mul, Complex.norm_conj] using congrArg norm (hc i)
    have hv : ‖v i‖ ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.mpr hi
    have hi' : conj (v i) ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj]; exact hv)
    refine ⟨conj (u i) / conj (v i), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_conj, hnorm, div_self hv]
    · apply PiLp.ext
      intro j
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi', mul_comm (conj _)]
      exact (hc j).symm
  · rintro ⟨c, hc, rfl⟩
    exact (ket_phase _ hc).symm

/-- The positive output of a Stern–Gerlach analyzer along n, for a unit direction. -/
def analyzer (n : Triple) : Spin.Op := asOp (density n)

theorem analyzer_eq (n : Triple) :
    analyzer n = (2 : ℂ)⁻¹ • (1 + Spin.axis n.x n.y n.z) := by
  rw [analyzer, Spin.axis, ← map_one asOp, ← map_add asOp, ← map_smul asOp]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [density] <;> ring

theorem analyzer_projection {n : Triple} (hn : radiusSq n = 1) :
    IsStarProjection (analyzer n) := (density_isProjection n hn).map asOp

theorem analyzer_fixed_iff (n : Triple) (v : Spin.Space) :
    analyzer n v = v ↔ Spin.axis n.x n.y n.z v = v := by
  rw [analyzer_eq]
  change (2 : ℂ)⁻¹ • (v + Spin.axis n.x n.y n.z v) = v ↔ _
  rw [inv_smul_eq_iff₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_smul, add_right_inj]

theorem born_ket (v : Spin.Space) {n : Triple} (hn : radiusSq n = 1) :
    born (ket v) n = Spin.prob (analyzer n) v := by
  have hp := analyzer_projection hn
  have hfix : analyzer n (analyzer n v) = analyzer n v := by
    change (analyzer n * analyzer n) v = _
    rw [hp.isIdempotentElem.eq]
  have h := ContinuousLinearMap.adjoint_inner_right (analyzer n) v (analyzer n v)
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq, hfix] at h
  rw [born, trace_mul_ket]
  change (⟪v, analyzer n v⟫_ℂ).re = _
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (analyzer n v)

def xPlus : Spin.Op := analyzer xAxis
def zPlus : Spin.Op := analyzer zAxis

theorem xPlus_eq : xPlus = (2 : ℂ)⁻¹ • (1 + Spin.pauliX) := by
  simp [xPlus, analyzer_eq, Spin.axis, xAxis, Spin.pauliX]

theorem analyzer_y : analyzer yAxis = Spin.yPlus := by
  simp [Spin.yPlus, analyzer_eq, Spin.axis, yAxis, Spin.pauliY]

theorem zPlus_eq : zPlus = (2 : ℂ)⁻¹ • (1 + Spin.pauliZ) := by
  simp [zPlus, analyzer_eq, Spin.axis, zAxis, Spin.pauliZ]

theorem zPlus_complement : zPlus + Spin.zMinus = 1 := by
  rw [zPlus_eq, Spin.zMinus]
  have h {D : Type} [Ring D] [Algebra ℂ D] (A : D) :
      (2 : ℂ)⁻¹ • (1 + A) + (2 : ℂ)⁻¹ • (1 - A) = 1 := by
    rw [← smul_add, inv_smul_eq_iff₀ (two_ne_zero : (2 : ℂ) ≠ 0), two_smul,
      sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
  exact h Spin.pauliZ

/-- Independently measure the three spin components and record the + frequencies. -/
def measurements (v : Spin.Space) : Triple :=
  ⟨Spin.prob xPlus v, Spin.prob Spin.yPlus v, Spin.prob zPlus v⟩

theorem frequencies_ket (v : Spin.Space) : frequencies (ket v) = measurements v := by
  rw [frequencies, born_ket v radiusSq_xAxis, born_ket v radiusSq_yAxis,
    born_ket v radiusSq_zAxis, analyzer_y]
  rfl

theorem reconstruct_measurements {v : Spin.Space} (hv : ‖v‖ = 1) :
    reconstruct (measurements v) = ket v := by
  rw [← frequencies_ket, reconstruct_frequencies (ket_isDensity hv)]

/-- Exact X/Y/Z data determine a unit vector up to phase. -/
theorem measurements_eq_iff {u v : Spin.Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    measurements u = measurements v ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  rw [← ket_eq_iff hu, ← frequencies_ket, ← frequencies_ket]
  exact ⟨frequencies_injective (ket_isDensity hu) (ket_isDensity hv), congrArg frequencies⟩

/-! ## Which data come from a pure state? -/

def IsPure (ρ : Mat) : Prop := ∃ v : Spin.Space, ‖v‖ = 1 ∧ ket v = ρ

private theorem minor_identity {ρ : Mat} (hd : ρ.det = 0) (i j k : Fin 2) :
    ρ j i * ρ i k = ρ i i * ρ j k := by
  rw [Matrix.det_fin_two, sub_eq_zero] at hd
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | rfl
    | exact mul_comm _ _
    | exact (mul_comm (ρ 1 0) (ρ 0 1)).trans hd.symm
    | exact hd.symm.trans (mul_comm (ρ 0 0) (ρ 1 1))

/-- A nonzero diagonal entry selects a column whose normalization recovers
a ket. The choice of column accommodates both poles of the sphere. -/
theorem ket_from_column {ρ : Mat} (hρ : IsDensity ρ) (hd : ρ.det = 0)
    {i : Fin 2} (hi : 0 < (ρ i i).re) :
    ket (WithLp.toLp 2 fun j => ρ j i / (Real.sqrt (ρ i i).re : ℂ)) = ρ := by
  have hs : (Real.sqrt (ρ i i).re : ℂ) * (Real.sqrt (ρ i i).re : ℂ) = ρ i i := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hi.le]
    exact Complex.ext rfl (Complex.nonneg_iff.mp hρ.1.diag_nonneg).2
  have hne : ρ i i ≠ 0 := fun h => by rw [h, Complex.zero_re] at hi; exact lt_irrefl _ hi
  apply Matrix.ext
  intro j k
  have hconj : conj (ρ k i) = ρ i k := hρ.1.isHermitian.apply i k
  rw [ket_apply]
  change ρ j i / (Real.sqrt (ρ i i).re : ℂ) * conj (ρ k i / (Real.sqrt (ρ i i).re : ℂ)) = _
  rw [map_div₀, Complex.conj_ofReal, hconj, div_mul_div_comm, hs, minor_identity hd,
    mul_div_cancel_left₀ _ hne]

theorem pure_iff_det_zero {ρ : Mat} (hρ : IsDensity ρ) : IsPure ρ ↔ ρ.det = 0 := by
  constructor
  · rintro ⟨v, _, rfl⟩
    exact ket_det v
  · intro hd
    have ht := congrArg Complex.re hρ.2
    rw [Matrix.trace_fin_two, Complex.add_re, Complex.one_re] at ht
    obtain ⟨i, hi⟩ : ∃ i, 0 < (ρ i i).re := by
      by_cases h : 0 < (ρ 0 0).re
      · exact ⟨0, h⟩
      · exact ⟨1, by linarith⟩
    let v : Spin.Space := WithLp.toLp 2 fun j => ρ j i / (Real.sqrt (ρ i i).re : ℂ)
    have hv : ket v = ρ := ket_from_column hρ hd hi
    refine ⟨v, ?_, hv⟩
    have ht' := hρ.2
    rw [← hv, ket_trace, ← Complex.ofReal_one, Complex.ofReal_inj] at ht'
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [ht', one_pow])

/-- Every point of the unit sphere is realized and every pure state lies on it. -/
theorem bloch_sphere (b : Triple) : IsPure (density b) ↔ radiusSq b = 1 := by
  constructor
  · rintro ⟨v, _, hv⟩
    have h := ket_det v
    rw [hv, density_det, Complex.ofReal_eq_zero] at h
    linarith
  · intro hb
    apply (pure_iff_det_zero ((bloch_ball b).mpr hb.le)).mpr
    rw [density_det, hb, sub_self, zero_div, Complex.ofReal_zero]

def purity (ρ : Mat) : ℝ := ((ρ * ρ).trace).re

theorem purity_density (b : Triple) : purity (density b) = (1 + radiusSq b) / 2 := by
  simpa only [born, purity, dot, radiusSq, sq] using born_density b b

theorem pure_iff_purity {ρ : Mat} (hρ : IsDensity ρ) : IsPure ρ ↔ purity ρ = 1 := by
  rw [← hρ.reconstruct, bloch_sphere, purity_density]
  constructor <;> intro h <;> linarith

theorem pure_data_iff (p : Triple) :
    (∃ v : Spin.Space, ‖v‖ = 1 ∧ measurements v = p) ↔ radiusSq (centered p) = 1 := by
  rw [← bloch_sphere]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (reconstruct_measurements hv).symm⟩
  · rintro ⟨v, hv, he⟩
    refine ⟨v, hv, ?_⟩
    rw [← frequencies_ket, he]
    exact frequencies_reconstruct p

/-- Predict an arbitrary additional analyzer setting from the three original settings. -/
theorem stern_gerlach {v : Spin.Space} (hv : ‖v‖ = 1) {n : Triple} (hn : radiusSq n = 1) :
    Spin.prob (analyzer n) v = (1 + dot n (centered (measurements v))) / 2 := by
  rw [← born_ket v hn, ← frequencies_ket, centered_frequencies (ket_isDensity hv),
    born_eq (ket_isDensity hv)]

/-- The signed precession of the state prepared along +Z in QM.Spin. -/
theorem precession_bloch (ω t : ℝ) :
    centered (measurements (Spin.psi ω t)) =
      ⟨0, -Real.sin (ω * t), Real.cos (ω * t)⟩ := by
  rw [← frequencies_ket, centered_frequencies (ket_isDensity (Spin.norm_psi ω t))]
  have hs := Real.sin_two_mul (ω * t / 2)
  have hc := Real.cos_two_mul (ω * t / 2)
  rw [show 2 * (ω * t / 2) = ω * t by ring] at hs hc
  ext <;> simp [coordinates, ket_apply, Spin.psi_fst, Spin.psi_snd, -Complex.ofReal_sin,
    -Complex.ofReal_cos] <;> nlinarith

/-! ## Stability and noisy data -/

def sqError (a b : Triple) : ℝ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 + (a.z - b.z) ^ 2

theorem sqError_nonneg (a b : Triple) : 0 ≤ sqError a b :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

@[simp] theorem sqError_self (a : Triple) : sqError a a = 0 := by simp [sqError]

theorem sqError_eq_zero_iff (a b : Triple) : sqError a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold sqError at h
    have hx := sq_nonneg (a.x - b.x)
    have hy := sq_nonneg (a.y - b.y)
    have hz := sq_nonneg (a.z - b.z)
    ext <;> nlinarith
  · rintro rfl
    exact sqError_self _

/-- Linear inversion multiplies the sum of squared frequency errors by two
when measured as a squared Hilbert–Schmidt distance. -/
theorem reconstruction_error (p q : Triple) :
    ((star (reconstruct p - reconstruct q) * (reconstruct p - reconstruct q)).trace).re =
      2 * sqError p q := by
  rw [reconstruct, reconstruct, star_sub, (density_hermitian _).star_eq,
    (density_hermitian _).star_eq, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, density, centered, sqError]
  ring

def scale (r : ℝ) (b : Triple) : Triple := ⟨r * b.x, r * b.y, r * b.z⟩

theorem analyzer_complete (n : Triple) : analyzer n + analyzer (scale (-1) n) = 1 := by
  rw [analyzer, analyzer, ← map_add, ← map_one asOp]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [density, scale] <;> ring

theorem born_complement {ρ : Mat} (hρ : IsDensity ρ) (n : Triple) :
    born ρ (scale (-1) n) = 1 - born ρ n := by
  rw [born_eq hρ, born_eq hρ]
  simp only [dot, scale]
  ring

theorem radiusSq_scale (r : ℝ) (b : Triple) : radiusSq (scale r b) = r ^ 2 * radiusSq b := by
  simp only [scale, radiusSq]
  ring

/-- Radial projection onto the closed unit ball, fixing the entire interior. -/
def clip (b : Triple) : Triple :=
  if radiusSq b ≤ 1 then b else scale (Real.sqrt (radiusSq b))⁻¹ b

private theorem radial_identity (r : ℝ) (u c : Triple) :
    sqError (scale r u) c = sqError (scale r u) u + r * sqError u c +
      (r - 1) * (radiusSq u - radiusSq c) := by
  simp only [sqError, scale, radiusSq]
  ring

theorem clip_spec (b : Triple) : radiusSq (clip b) ≤ 1 ∧
    ∀ c, radiusSq c ≤ 1 → sqError b (clip b) + sqError (clip b) c ≤ sqError b c := by
  by_cases hb : radiusSq b ≤ 1
  · rw [clip, ite_eq_left hb]
    exact ⟨hb, fun _ _ => by simp⟩
  let r := Real.sqrt (radiusSq b)
  let u := scale r⁻¹ b
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (le_of_not_ge hb)
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hrsq : r ^ 2 = radiusSq b := Real.sq_sqrt (by linarith)
  have hu : radiusSq u = 1 := by
    rw [show u = scale r⁻¹ b from rfl, radiusSq_scale, inv_pow, ← hrsq,
      inv_mul_cancel₀ (pow_ne_zero 2 hr₀)]
  have he : scale r u = b := by
    ext <;> simp [u, scale, mul_inv_cancel_left₀ hr₀]
  rw [clip, ite_eq_right hb]
  refine ⟨hu.le, ?_⟩
  intro c hc
  have h := radial_identity r u c
  rw [he, hu] at h
  change sqError b u + sqError u c ≤ sqError b c
  rw [h]
  exact (add_le_add_right (le_mul_of_one_le_left (sqError_nonneg u c) hr) _).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hc)))

/-- Equal weights for the three settings. This estimator also accepts data
outside the physical region. -/
def bestFit (p : Triple) : Mat := density (clip (centered p))

theorem bestFit_isDensity (p : Triple) : IsDensity (bestFit p) :=
  (bloch_ball _).mpr (clip_spec _).1

theorem bestFit_exact {ρ : Mat} (hρ : IsDensity ρ) : bestFit (frequencies ρ) = ρ := by
  rw [bestFit, centered_frequencies hρ, clip, ite_eq_left hρ.in_ball, hρ.reconstruct]

private theorem centered_error (p q : Triple) :
    sqError (centered p) (centered q) = 4 * sqError p q := by
  simp only [sqError, centered]
  ring

theorem fit_bound (p : Triple) {ρ : Mat} (hρ : IsDensity ρ) :
    sqError p (frequencies (bestFit p)) + sqError (frequencies (bestFit p)) (frequencies ρ) ≤
      sqError p (frequencies ρ) := by
  have hfit : centered (frequencies (bestFit p)) = clip (centered p) := by
    rw [centered_frequencies (bestFit_isDensity p), bestFit, coordinates_density]
  have h := (clip_spec (centered p)).2 (coordinates ρ) hρ.in_ball
  rw [← hfit, ← centered_frequencies hρ, centered_error, centered_error, centered_error] at h
  linarith

/-- The unique density matrix minimizing the sum of squared errors in the
three observed positive-outcome frequencies. -/
theorem least_squares_unique (p : Triple) :
    ∃! ρ, IsDensity ρ ∧ ∀ σ, IsDensity σ →
      sqError p (frequencies ρ) ≤ sqError p (frequencies σ) := by
  refine ⟨bestFit p, ⟨bestFit_isDensity p, ?_⟩, ?_⟩
  · intro σ hσ
    exact (le_add_of_nonneg_right (sqError_nonneg _ _)).trans (fit_bound p hσ)
  · rintro σ ⟨hσ, hm⟩
    symm
    apply frequencies_injective (bestFit_isDensity p) hσ
    apply (sqError_eq_zero_iff _ _).mp
    linarith [hm _ (bestFit_isDensity p), fit_bound p hσ,
      sqError_nonneg (frequencies (bestFit p)) (frequencies σ)]

/-! ## Exact examples -/

/-- The ideal frequencies from Chapter 3, Example 3.6 of QuadriviumPress. -/
def exampleData : Triple := ⟨4 / 5, 1 / 10, 1 / 2⟩

def exampleKet : Spin.Space :=
  !₂[(Real.sqrt (1 / 2) : ℂ), ((3 - 4 * I) / 5) * (Real.sqrt (1 / 2) : ℂ)]

theorem example_density : ket exampleKet = reconstruct exampleData := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [ket_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    norm_num [exampleKet, exampleData, reconstruct, centered, density] <;> nlinarith

theorem example_tomography :
    centered exampleData = ⟨3 / 5, -4 / 5, 0⟩ ∧
    ‖exampleKet‖ = 1 ∧ measurements exampleKet = exampleData := by
  refine ⟨by ext <;> norm_num [exampleData, centered], ?_, ?_⟩
  · have ht : (ket exampleKet).trace = 1 := by
      rw [example_density, reconstruct, density_trace]
    rw [ket_trace, ← Complex.ofReal_one, Complex.ofReal_inj] at ht
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [ht, one_pow])
  · rw [← frequencies_ket, example_density, frequencies_reconstruct]

/-- A diagonal mixture with populations 3/4 and 1/4. -/
theorem example_mixed :
    IsDensity (reconstruct ⟨1 / 2, 1 / 2, 3 / 4⟩) ∧
    purity (reconstruct ⟨1 / 2, 1 / 2, 3 / 4⟩) = 5 / 8 := by
  simp only [reconstruct, bloch_ball, purity_density]
  norm_num [radiusSq, centered]

theorem three_certain_impossible :
    ¬ ∃ ρ, IsDensity ρ ∧ frequencies ρ = ⟨1, 1, 1⟩ := by
  rintro ⟨ρ, hρ, hp⟩
  have h := hρ.in_ball
  rw [← centered_frequencies hρ, hp] at h
  norm_num [radiusSq, centered] at h

theorem fit_three_certain :
    coordinates (bestFit ⟨1, 1, 1⟩) =
      ⟨(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹⟩ := by
  rw [bestFit, coordinates_density]
  norm_num [clip, radiusSq, scale, centered]

end QM.Tomography
end
