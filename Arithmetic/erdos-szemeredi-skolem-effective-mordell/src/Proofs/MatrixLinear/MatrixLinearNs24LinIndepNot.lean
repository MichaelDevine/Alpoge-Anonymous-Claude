module

public import Proofs.SchemesCurves.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

private lemma lin_indep_not_of_submodule_lem {A M : Type} [Field A] [AddCommGroup M]
    [Module A M] {r : ℕ} (s : Set M) (hs : Module.rank A (Submodule.span A s) ≤ r)
    (v : Fin (r + 1) → M) (core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ s) : ¬LinearIndependent A v := fun h => by
  have hv' : LinearIndependent A fun j => (⟨v j, Submodule.subset_span (core_arithmetic_eq_lem_15176 j)⟩ :
      Submodule.span A s) :=
    LinearIndependent.of_comp (Submodule.span A s).subtype h
  have := hv'.cardinal_le_rank.trans hs
  simp at this

theorem matrix_linear_eq_lem_13650 : IsSubmoduleMatrixLePred := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  set M := Matrix.of fun i j => μ.form (γ i) (𝒟.schemesCurvesDef_20 (z j))
  refine IsReduced.eq_zero _ ?_
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro (P : Ideal R) (hP : P.IsPrime)
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
  set y := algebraMap R P.ResidueField
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp <|
    lin_indep_not_of_submodule_lem _ (hrank P.ResidueField y)
      (fun j => μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 (z j))) fun j => ⟨z j, rfl⟩
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hk (congrFun h k), ?_⟩
  funext i
  simpa [M, Matrix.mulVec, dotProduct, SchemesCurvesNs262.MatrixLinearNs1306.mvpolyPolyCoeffDef, mul_comm] using congrFun hc (γ i)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
