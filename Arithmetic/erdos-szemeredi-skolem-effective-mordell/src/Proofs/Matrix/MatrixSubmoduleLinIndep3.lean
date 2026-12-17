module

public import Proofs.Derivation.DerivationKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

private lemma lin_indep_of_submodule_lem_4 {A M : Type} [Field A] [AddCommGroup M]
    [Module A M] {r : ℕ} (s : Set M) (hs : Module.rank A (Submodule.span A s) ≤ r)
    (v : Fin (r + 1) → M) (aux_sym_6589 : ∀ j, v j ∈ s) : ¬LinearIndependent A v := fun h => by
  have hv' : LinearIndependent A fun j => (⟨v j, Submodule.subset_span (aux_sym_6589 j)⟩ :
      Submodule.span A s) :=
    LinearIndependent.of_comp (Submodule.span A s).subtype h
  have := hv'.cardinal_le_rank.trans hs
  simp at this

theorem aux_lem_32440 : matrixDetSubmoduleDef_2 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  set M := Matrix.of fun i j => μ.form (γ i) (𝒟.linearMapDef_2 (z j))
  refine IsReduced.eq_zero _ ?_
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro (P : Ideal R) (hP : P.IsPrime)
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
  set y := algebraMap R P.ResidueField
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp <|
    lin_indep_of_submodule_lem_4 _ (hrank P.ResidueField y)
      (fun j => μ.aux_sym_77 y (𝒟.linearMapDef_2 (z j))) fun j => ⟨z j, rfl⟩
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hk (congrFun h k), ?_⟩
  funext i
  simpa [M, Matrix.mulVec, dotProduct, aux_sym_2482.aux_sym_5061.aux_sym_77, mul_comm] using congrFun hc (γ i)

end aux_sym_5167.aux_sym_6953.AuxNs60
