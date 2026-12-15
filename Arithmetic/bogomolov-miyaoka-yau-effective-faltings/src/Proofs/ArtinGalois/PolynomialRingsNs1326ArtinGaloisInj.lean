module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_prop_of_inj_lem_50 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : Exceptional e fun i => f (v i)) : Exceptional e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 f.toIntAlgHom v H).symm

theorem mvpoly_poly_eq_zero_lem_108 (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hA : S.PolynomialRingsNs20 g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ ∧ S.abelianHeightsDef_224 Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, h_eq_hyp_7248, ζ, T₀, IsConvexMeasureExistsPred82, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let h_step_hyp_11688 : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_step_hyp_55278 : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 h_step_hyp_11688 := by
    refine ⟨IsConvexMeasureExistsPred82.1.1, Subtype.ext IsConvexMeasureExistsPred82.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (K₀.val.restrictScalars S.k) h_step_hyp_11688 (S.ρ i)
    exact this.symm.trans (IsConvexMeasureExistsPred82.1.2.2 i)
  obtain ⟨Z₀, h_le_hyp_14048⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_step_hyp_55278.2.2
    ⟨h_eq_hyp_7248, h_step_hyp_55278.1, by rw [h_step_hyp_55278.2.1]; exact one_ne_zero⟩
  have mvpoly_poly_coeff_eq_lem_106 : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ h_le_hyp_14048) IsConvexMeasureExistsPred82.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, h_eq_hyp_7248, h_step_hyp_11688, T₀,
    ⟨h_step_hyp_55278, h_le_hyp_14048, AlgebraicIndependent.of_comp K₀.val IsConvexMeasureExistsPred82.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine artin_galois_prop_of_inj_lem_50 K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := IsConvexMeasureExistsPred82.2.2.2 l
    unfold AlgOfSize at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.matrix_linear_eq_lem_944 K₀.val Z₀, mvpoly_poly_coeff_eq_lem_106, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem artin_galois_prop_lem_1010 (S : MatrixLinearNs708) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} {h_eq_hyp_7248 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 ζ) (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (h_step_hyp_21332 : S.abelianHeightsDef_224 Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.CoreArithmeticNs62 S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.artinGaloisDef_1462 Z := (S.artin_galois_iff_lem_514 Z c).2 fun p _ => by rw [h_step_hyp_21332]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S ⟨h_eq_hyp_7248, ζ, hζ, IsConvexMeasureExistsPred82, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold MatrixLinearNs708.const
    rw [S.G.matrix_eq_lem_46, e]
  rw [S.G.matrix_eq_lem_46, hcomp, ← S.G.matrix_eq_lem_46, ht, map_add, hconst]

end Corollaries.LogCotangent.PolynomialRingsNs1326
