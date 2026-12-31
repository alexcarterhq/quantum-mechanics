module

public import QM.Boson.TensorSum

/-!
# Full-domain identification of the particle Hamiltonian

The k-particle coordinates of dΓ(H)x are the sum of H acting on each
slot of the corresponding wavefunction. Conversely these identities
at every k determine the entire closed graph.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem coordinates_event (x : Space ι) (k : ℕ) :
    coordinates ι k (numberEvent ι {(k : ℝ)} x) = coordinates ι k x := by
  ext p
  simp only [coordinates_apply, numberEvent_apply (measurableSet_singleton _),
    Set.mem_singleton_iff, grade_occupancy, ite_true]

omit [DecidableEq ι] in
theorem sector_projection_mem (x : Space ι) (k : ℕ) :
    numberEvent ι {(k : ℝ)} x ∈ sector ι k := by
  rw [sector_eq_range]
  exact ⟨x, rfl⟩

theorem coordinates_dGamma_ket (H : Matrix ι ι ℂ) {n : Occupation ι} (hn : grade n = k) :
    coordinates ι k (dGammaCore H (e n) : Space ι) =
      tensorSum H k (coordinates ι k (ket n)) := by
  obtain ⟨p, rfl⟩ := exists_occupancy n hn
  have hp : packet (port ∘ p) = normalizer (occupancy p) • e (occupancy p) := by
    rw [packet, ← List.map_ofFn, prepare_ports]
    rfl
  have he := coordinates_dGamma_packet H (port ∘ p)
  rw [hp, map_smul, Submodule.coe_smul, Submodule.coe_smul, coe_e,
    map_smul, map_smul, map_smul] at he
  exact (smul_right_injective _ (normalizer_ne_zero _)) he

theorem coordinates_dGammaCore (H : Matrix ι ι ℂ) (x : core ι) (k : ℕ) :
    coordinates ι k (dGammaCore H x : Space ι) =
      tensorSum H k (coordinates ι k x.val) := by
  induction x using core_induction with
  | he n =>
    rw [coe_e]
    by_cases h : grade n = k
    · exact coordinates_dGamma_ket H h
    have hz : coordinates ι k (ket n) = 0 := by
      ext p
      have hn : n ≠ occupancy p := by rintro rfl; exact h (grade_occupancy _)
      simp [coordinates_apply, hn]
    rw [hz, map_zero]
    ext p
    have hn : (dGammaCore H (e n) : Space ι) (occupancy p) = 0 := by
      by_contra he
      exact h ((dGammaCore_grade H n _ he).symm.trans (grade_occupancy _))
    simp [coordinates_apply, hn]
  | hz => simp
  | ha u v hu hv => simp only [map_add, Submodule.coe_add, hu, hv]
  | hs c u hu => simp only [map_smul, Submodule.coe_smul, hu]

theorem dGamma_sector (H : Matrix ι ι ℂ) (x : (dGamma H).domain)
    (hx : x.val ∈ sector ι k) : dGamma H x ∈ sector ι k := by
  obtain ⟨hp, he⟩ := (dGammaCore_grade Hᴴ).event_graph
    (measurableSet_singleton (k : ℝ)) x
  rw [sector_projection]
  exact he.symm.trans (congrArg (dGamma H) (Subtype.ext ((sector_projection _).mp hx)))

theorem tensorSum_symmetric (H : Matrix ι ι ℂ) (ψ : symmetricSector ι k) :
    tensorSum H k ψ.val ∈ symmetricSector ι k := by
  let z : core ι := ⟨pack ψ.val, sector_le_core (pack_mem ψ.val)⟩
  rw [← coordinates_pack ψ.property]
  change tensorSum H k (coordinates ι k z.val) ∈ _
  rw [← coordinates_dGammaCore]
  exact coordinates_mem _

/-- The identity requires only membership in the actual domain of dΓ(H). -/
theorem coordinates_dGamma (H : Matrix ι ι ℂ) (x : (dGamma H).domain) (k : ℕ) :
    coordinates ι k (dGamma H x) = tensorSum H k (coordinates ι k x.val) := by
  let z : core ι := ⟨_, sector_le_core (sector_projection_mem x.val k)⟩
  obtain ⟨_, he⟩ := (dGammaCore_grade Hᴴ).event_graph
    (measurableSet_singleton (k : ℝ)) x
  have hz : (dGammaCore H z : Space ι) = numberEvent ι {(k : ℝ)} (dGamma H x) :=
    (dGamma_on_core H z).symm.trans he
  rw [← coordinates_event (dGamma H x), ← hz, coordinates_dGammaCore]
  change tensorSum H k (coordinates ι k (numberEvent ι {(k : ℝ)} x.val)) = _
  rw [coordinates_event]

/-- Reconstruct each output row from its entire finite-particle block. -/
theorem row_from_sector (H : Matrix ι ι ℂ) (x : Space ι) (n : Occupation ι) :
    row (dGammaCore Hᴴ) x n =
      pack (tensorSum H (grade n) (coordinates ι (grade n) x)) n := by
  let k := grade n
  let z : core ι := ⟨_, sector_le_core (sector_projection_mem x k)⟩
  have hz : (dGammaCore H z : Space ι) ∈ sector ι k := by
    rw [← dGamma_on_core]
    exact dGamma_sector H _ (sector_projection_mem x k)
  have he : coordinates ι k (dGammaCore H z : Space ι) =
      tensorSum H k (coordinates ι k x) := by
    rw [coordinates_dGammaCore]
    change tensorSum H k (coordinates ι k (numberEvent ι {(k : ℝ)} x)) = _
    rw [coordinates_event]
  change _ = pack (tensorSum H k (coordinates ι k x)) n
  rw [← he, pack_coordinates hz, ← dGamma_on_core]
  refine Eq.trans ?_ (maximal_apply (dGammaCore Hᴴ) _ n).symm
  change _ = row (dGammaCore Hᴴ) (numberEvent ι {(k : ℝ)} x) n
  rw [(dGammaCore_grade Hᴴ).event_row (measurableSet_singleton _), ite_eq_left]
  exact Set.mem_singleton _

/-- The blockwise equations also suffice for membership in the closed graph. -/
theorem dGamma_graph_coordinates (H : Matrix ι ι ℂ) (x y : Space ι) :
    (x,y) ∈ (dGamma H).graph ↔
      ∀ k : ℕ, coordinates ι k y = tensorSum H k (coordinates ι k x) := by
  constructor
  · intro h k
    obtain ⟨v, hv, he⟩ := (dGamma H).mem_graph_iff.mp h
    change v.val = x at hv
    change dGamma H v = y at he
    rw [← hv, ← he, coordinates_dGamma]
  intro h
  have hw : row (dGammaCore Hᴴ) x = ⇑y := by
    funext n
    rw [row_from_sector, ← h, ← coordinates_event y,
      pack_coordinates (sector_projection_mem y _),
      numberEvent_apply (measurableSet_singleton _), ite_eq_left (Set.mem_singleton _)]
  have hd : x ∈ (dGamma H).domain := by
    rw [dGamma, maximal_domain_iff, hw]
    exact y.memℓp
  refine (dGamma H).mem_graph_iff.mpr ⟨⟨x, hd⟩, rfl, ?_⟩
  exact lp.ext (funext fun n => (maximal_apply (dGammaCore Hᴴ) _ n).trans (congrFun hw n))

end QM.Boson
end
