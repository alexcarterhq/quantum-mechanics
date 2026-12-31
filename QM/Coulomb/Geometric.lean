module

public import QM.Coulomb.Preparation

/-!
# Recurrent states that never return exactly

A geometric distribution of level probabilities can be prepared for
every ratio strictly between zero and one. These states give explicit
counterexamples to exact periodicity in the bound subspace.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory Filter
open scoped Topology

variable (H : HydrogenAtom 3)

theorem next_level_zero (hk : 0 < H.k) (x : SpaceDHilbertSpace 3) {N : ℕ}
    (h : partialBound H N x = x) : levelFilter H N x = 0 := by
  rw [partialBound_lt H hk] at h
  have ha := (Spectral.event_fixed_iff _ (closure_self_adjoint H)
    (measurableSet_Iio (a := H.energyLevel N)) x).mp h
  apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H) (measurableSet_singleton _) x).mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha] with E he
  exact ne_of_lt he

theorem geometric_tail {q : ℝ} (hq : q < 1) (N : ℕ) :
    1 - ∑ n ∈ Finset.range N, (1-q) * q^n = q^N := by
  rw [← Finset.mul_sum, geom_sum_eq hq.ne]
  field_simp [sub_ne_zero.mpr hq.ne]
  ring

theorem geometric_state (hk : 0 < H.k) {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    ∃ x : (hamiltonian H).domain, ‖x.val‖ = 1 ∧ boundFilter H x.val = x.val ∧
      ∀ n, ‖levelFilter H n x.val‖ ^ 2 = (1-q)*q^n := by
  have hs := (hasSum_geometric_of_lt_one hq.le hl).mul_left (1-q)
  rw [mul_inv_cancel₀ (sub_pos.mpr hl).ne'] at hs
  exact prepare_law H hk _ (fun n => mul_nonneg (sub_nonneg.mpr hl.le) (pow_nonneg hq.le n)) hs

/-- A single normalized packet returns to arbitrary precision along the
explicit times and never returns exactly, even up to a common phase. -/
theorem recurrent_aperiodic (hk : 0 < H.k) {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    ∃ x : (hamiltonian H).domain, ‖x.val‖ = 1 ∧ boundFilter H x.val = x.val ∧
      (∀ n, ‖levelFilter H n x.val‖ ^ 2 = (1-q)*q^n) ∧
      (∀ N, ‖partialBound H N x.val - x.val‖ ^ 2 = q^N) ∧
      (∀ N, ‖propagator H (returnTime H N) x.val - x.val‖ ^ 2 ≤ 4*q^N) ∧
      Tendsto (fun N => propagator H (returnTime H N) x.val) atTop (𝓝 x.val) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ z : ℂ, propagator H t x.val ≠ z • x.val := by
  obtain ⟨x,hn,hb,hw⟩ := geometric_state H hk hq hl
  have hm : (energyMeasure H x.val).real (Set.Iio 0) = 1 := by
    have h : ‖boundFilter H x.val‖ ^ 2 = (energyMeasure H x.val).real (Set.Iio 0) :=
      Spectral.event_weight _ (closure_self_adjoint H) measurableSet_Iio _
    rw [← h,hb,hn,one_pow]
  refine ⟨x,hn,hb,hw,?_,?_,?_,?_⟩
  · intro N
    have h := bound_truncation H hk x.val (Finset.range N)
    rw [partialBound_apply]
    simp_rw [hb,hm,hw,geometric_tail hl] at h
    exact h
  · intro N
    have h := recurrence_probability H hk x.val N
    simp_rw [hb,hm,hw,geometric_tail hl] at h
    exact h
  · simpa only [hb] using bound_recurrence H hk x.val
  · intro t ht z he
    obtain ⟨N,hN⟩ := finite_of_return H hk x.val ht he
    have hw' := hw N
    rw [next_level_zero H hk x.val hN,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hw'
    exact (mul_pos (sub_pos.mpr hl) (pow_pos hq N)).ne hw'

end QM.Coulomb
