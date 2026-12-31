module

public import QM.Boson.Gamma

/-!
# Covariance on the closed operator domains

An intertwining identity for the algebraic lifts extends to the closed
graphs by matched number cutoffs. We prove covariance of creation,
annihilation and one-body Hamiltonians, including for isometric mode
embeddings. For a unitary change of basis the graph inclusions are equalities.
-/

@[expose] public section
noncomputable section
namespace QM.Boson

open scoped lp ENNReal ComplexConjugate InnerProductSpace Topology

open scoped Matrix
open Filter

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transport both coordinates of a graph point by a fixed isometry. -/
def GraphMap (T : Operator ι) (S : Operator κ) (U : Space ι →ₗᵢ[ℂ] Space κ) : Prop :=
  ∀ x : T.domain, (U x.val, U (T x)) ∈ S.graph

omit [Fintype ι] [Fintype κ] in
theorem GraphMap.point {T : Operator ι} {S : Operator κ}
    {U : Space ι →ₗᵢ[ℂ] Space κ} (h : GraphMap T S U) {x y : Space ι}
    (hxy : (x,y) ∈ T.graph) : (U x, U y) ∈ S.graph := by
  obtain ⟨v, hv, he⟩ := T.mem_graph_iff.mp hxy
  change v.val = x at hv
  change T v = y at he
  rw [← hv, ← he]
  exact h v

omit [Fintype ι] [Fintype κ] in
theorem GraphMap.domain {T : Operator ι} {S : Operator κ}
    {U : Space ι →ₗᵢ[ℂ] Space κ} (h : GraphMap T S U) {x : Space ι}
    (hx : x ∈ T.domain) : U x ∈ S.domain := by
  obtain ⟨v, hv, _⟩ := S.mem_graph_iff.mp (h ⟨x, hx⟩)
  change v.val = U x at hv
  exact hv ▸ v.property

omit [Fintype ι] [Fintype κ] in
theorem GraphMap.action {T : Operator ι} {S : Operator κ}
    {U : Space ι →ₗᵢ[ℂ] Space κ} (h : GraphMap T S U) (x : T.domain) :
    S ⟨U x.val, h.domain x.property⟩ = U (T x) := by
  obtain ⟨v, hv, he⟩ := S.mem_graph_iff.mp (h x)
  exact (congrArg S (Subtype.ext hv.symm)).trans he

variable [DecidableEq ι] [DecidableEq κ] {A : Matrix κ ι ℂ}

theorem CorePair.gamma_graph {F G : CoreOp ι} {F' G' : CoreOp κ} {s t : ℕ}
    (h : CorePair F G) (hh : Homogeneous F s t) (h' : CorePair F' G')
    (hA : Aᴴ * A = 1) (he : ∀ x, gammaCore A (F x) = F' (gammaCore A x)) :
    GraphMap (maximalAdjoint G) (maximalAdjoint G') (gamma hA) := by
  intro x
  have hx := h.graph_limit hh x
  have h₁ := ((gamma hA).continuous.tendsto _).comp hx.fst_nhds
  have h₂ := ((gamma hA).continuous.tendsto _).comp hx.snd_nhds
  refine IsClosed.mem_of_tendsto (maximal_closed G') (h₁.prodMk_nhds h₂)
    (.of_forall fun N => ?_)
  let z := cutoff x.val (N + s)
  change (gamma hA z.val, gamma hA (F z).val) ∈ (maximalAdjoint G').graph
  rw [gamma_core, gamma_core, he]
  exact LinearPMap.le_graph_of_le h'.le_maximal ((onCore F').mem_graph (gammaCore A z))

/-- Closed orbital creation. -/
def createOrbital (u : ι → ℂ) : Operator ι := maximalAdjoint (annihilator u)

/-- Closed orbital annihilation. -/
def removeOrbital (u : ι → ℂ) : Operator ι := maximalAdjoint (creator u)

theorem createOrbital_closure (u : ι → ℂ) :
    (onCore (creator u)).closure = createOrbital u :=
  (orbital_pair u).closure_eq (creator_grade u)

theorem removeOrbital_closure (u : ι → ℂ) :
    (onCore (annihilator u)).closure = removeOrbital u :=
  (orbital_pair u).symm.closure_eq ((orbital_pair u).reverse_grade (creator_grade u))

theorem gamma_creation (hA : Aᴴ * A = 1) (u : ι → ℂ) :
    GraphMap (createOrbital u) (createOrbital (A.mulVec u)) (gamma hA) :=
  (orbital_pair u).gamma_graph (creator_grade u) (orbital_pair _) hA (gammaCore_creator A u)

theorem gamma_annihilation (hA : Aᴴ * A = 1) (u : ι → ℂ) :
    GraphMap (removeOrbital u) (removeOrbital (A.mulVec u)) (gamma hA) := by
  apply (orbital_pair u).symm.gamma_graph ((orbital_pair u).reverse_grade (creator_grade u))
    (orbital_pair _).symm
  intro x
  rw [gammaCore_annihilator, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

variable {H : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}

theorem gammaCore_dGamma (he : A * H = K * A) (x : core ι) :
    gammaCore A (dGammaCore H x) = dGammaCore K (gammaCore A x) := by
  induction x using creation_induction with
  | hv => simp
  | hc u x ih =>
    rw [dGamma_creator, map_add, gammaCore_creator, gammaCore_creator, gammaCore_creator,
      dGamma_creator, ih, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]
  | hz => simp
  | ha x y hx hy => simp only [map_add, hx, hy]
  | hs c x hx => simp only [map_smul, hx]

/-- No norm estimate or global boundedness hypothesis on dΓ(H) or dΓ(K). -/
theorem gamma_dGamma (hA : Aᴴ * A = 1) (he : A * H = K * A) :
    GraphMap (dGamma H) (dGamma K) (gamma hA) :=
  (dGammaCore_pair H).gamma_graph (dGammaCore_grade H) (dGammaCore_pair K)
    hA (gammaCore_dGamma he)

theorem gamma_number (hA : Aᴴ * A = 1) :
    GraphMap (number ι) (number κ) (gamma hA) := by
  rw [← dGamma_identity, ← dGamma_identity]
  exact gamma_dGamma hA (by rw [Matrix.mul_one, Matrix.one_mul])

theorem gamma_graph_iff {T : Operator ι} {S : Operator κ}
    (hA : Aᴴ * A = 1) (hB : (Aᴴ)ᴴ * Aᴴ = 1) (hf : GraphMap T S (gamma hA))
    (hr : GraphMap S T (gamma hB)) (x y : Space ι) :
    (gamma hA x, gamma hA y) ∈ S.graph ↔ (x,y) ∈ T.graph := by
  refine ⟨fun h => ?_, hf.point⟩
  simpa only [gamma_inverse hA hB] using hr.point h

theorem gamma_creation_iff (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1) (u : ι → ℂ)
    (x y : Space ι) :
    (gamma hA x, gamma hA y) ∈ (createOrbital (A.mulVec u)).graph ↔
      (x,y) ∈ (createOrbital u).graph := by
  have hb : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hB]
  have hr := gamma_creation hb (A.mulVec u)
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at hr
  exact gamma_graph_iff hA hb (gamma_creation hA u) hr x y

theorem gamma_annihilation_iff (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1) (u : ι → ℂ)
    (x y : Space ι) :
    (gamma hA x, gamma hA y) ∈ (removeOrbital (A.mulVec u)).graph ↔
      (x,y) ∈ (removeOrbital u).graph := by
  have hb : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hB]
  have hr := gamma_annihilation hb (A.mulVec u)
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] at hr
  exact gamma_graph_iff hA hb (gamma_annihilation hA u) hr x y

theorem gamma_dGamma_iff (hA : Aᴴ * A = 1) (hB : A * Aᴴ = 1)
    (he : A * H = K * A) (x y : Space ι) :
    (gamma hA x, gamma hA y) ∈ (dGamma K).graph ↔ (x,y) ∈ (dGamma H).graph := by
  have hb : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hB]
  have hr : Aᴴ * K = H * Aᴴ := by
    calc
      _ = (Aᴴ * (K * A)) * Aᴴ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one]
      _ = _ := by rw [← he, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  exact gamma_graph_iff hA hb (gamma_dGamma hA he) (gamma_dGamma hb hr) x y

end QM.Boson
end
