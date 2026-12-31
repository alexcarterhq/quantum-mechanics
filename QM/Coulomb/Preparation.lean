module

public import QM.Coulomb.Periodic

/-!
# Preparing a prescribed distribution of hydrogen bound energies

For every distribution on the positive principal numbers, there is a
unit vector in the Hamiltonian domain with exactly that energy law.
In particular its bound amplitudes need only be square summable.
-/

@[expose] public section
noncomputable section
namespace QM.Coulomb

open QuantumMechanics MeasureTheory
open scoped InnerProductSpace

variable (H : HydrogenAtom 3)

theorem level_indicators (hk : 0 < H.k) {n : ℕ} (v : SpaceDHilbertSpace 3)
    (hv : levelFilter H n v = v) (m : ℕ) :
    levelFilter H m v = if n = m then v else 0 := by
  by_cases he : n = m
  · subst m
    simpa using hv
  rw [ite_eq_right he]
  have ha := (Spectral.event_fixed_iff _ (closure_self_adjoint H)
    (measurableSet_singleton (H.energyLevel n)) v).mp hv
  apply (Spectral.diagonal_zero_iff _ (closure_self_adjoint H)
    (measurableSet_singleton (H.energyLevel m)) v).mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact ha.mono fun _ hr => Set.disjoint_left.mp (level_disjoint H hk he) hr

theorem level_family (hk : 0 < H.k) :
    ∃ u : ℕ → SpaceDHilbertSpace 3, Orthonormal ℂ u ∧
      ∀ n, levelFilter H n (u n) = u n := by
  choose v hn hv using level_eigenvector H hk
  let u : ℕ → SpaceDHilbertSpace 3 := fun n => (v n).val
  refine ⟨u,⟨fun i => hn i, ?_⟩, ?_⟩
  · intro i j h
    exact levels_orthogonal H hk h (v i) (v j) (hv i).apply_eq (hv j).apply_eq
  · intro n
    exact (Spectral.fixed_singleton _ (closure_self_adjoint H) _ _).mpr
      ⟨(v n).property,(hv n).apply_eq⟩

theorem packet_of_amplitudes (hk : 0 < H.k) (c : ℕ → ℂ)
    (hc : Summable (fun i => ‖c i‖ ^ 2)) :
    ∃ y : SpaceDHilbertSpace 3, boundFilter H y = y ∧
      ∀ n, ‖levelFilter H n y‖ ^ 2 = ‖c n‖ ^ 2 := by
  obtain ⟨u,hu,hl⟩ := level_family H hk
  have hs : Summable (fun i => c i • u i) :=
    (hu.orthogonalFamily.summable_iff_norm_sq_summable c).mpr hc
  let y := ∑' i, c i • u i
  have he : HasSum (fun i => c i • u i) y := hs.hasSum
  have hfilter (m : ℕ) : levelFilter H m y = c m • u m := by
    have h := he.mapL (levelFilter H m)
    apply h.unique
    refine (hasSum_ite_eq m (c m • u m)).congr_fun fun n => ?_
    rw [map_smul, level_indicators H hk (u n) (hl n)]
    split_ifs with heq
    · rw [heq]
    · rw [smul_zero]
  refine ⟨y,?_,fun n => by rw [hfilter, norm_smul, hu.1, mul_one]⟩
  exact (bound_hasSum H hk y).unique (he.congr_fun fun n => hfilter n)

theorem prepare_law (hk : 0 < H.k) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hs : HasSum p 1) :
    ∃ x : (hamiltonian H).domain, ‖x.val‖ = 1 ∧ boundFilter H x.val = x.val ∧
      ∀ n, ‖levelFilter H n x.val‖ ^ 2 = p n := by
  let c := fun n => (Real.sqrt (p n) : ℂ)
  have hc : (fun n => ‖c n‖ ^ 2) = p := by
    funext n
    simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp n)]
  obtain ⟨y,hb,hw⟩ := packet_of_amplitudes H hk c (by rw [hc]; exact hs.summable)
  have hl : ∀ n, ‖levelFilter H n y‖ ^ 2 = p n := fun n => (hw n).trans (congrFun hc n)
  have hd := bound_domain H hk (show y ∈ boundSpace H from ⟨y,hb⟩)
  refine ⟨⟨y,hd⟩,?_,hb,hl⟩
  have he := (bound_weight H hk y).unique (hs.congr_fun fun n => hl n)
  have hn : ‖boundFilter H y‖ ^ 2 = 1 :=
    (Spectral.event_weight _ (closure_self_adjoint H) measurableSet_Iio y).trans he
  rw [hb] at hn
  exact (sq_eq_one_iff.mp hn).resolve_right (by linarith [norm_nonneg y])

end QM.Coulomb
