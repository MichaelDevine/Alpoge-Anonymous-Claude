module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart14
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem abelian_heights_eq_lem_1700 (T : SchemesCurvesStruct92 W) :
    matrixLinearDef_1008 (schemesCurvesDef_452 W g T) = g (matrixLinearDef_1008 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem abelian_heights_eq_lem_1708 (T : SchemesCurvesStruct92 W) :
    matrixLinearDef_378 (schemesCurvesDef_452 W g T) = g (matrixLinearDef_378 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem inj_prop_lem_46 : Function.Injective (schemesCurvesDef_452 W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem abelian_heights_eq_lem_804 {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = matrixLinearDef_1008 Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem abelian_heights_prop_lem_654 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) :
    AbelianHeightsStruct36 := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ h_ne_zero_hyp_408 ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, h_step_hyp_49662, hx⟩ :=
    abelian_heights_iff_lem_86 hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (schemesCurvesDef_452 W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (inj_prop_lem_46 W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨coeff_ne_zero_of_val_lem, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ coeff_ne_zero_of_val_lem ?_, by rw [h_step_hyp_49662, hφ, map_zero]⟩
    exact inj_prop_lem_46 W₁ g (h.trans (map_zero _).symm)
  have h_eq_hyp_986 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (prodDef_124 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = prodDef_124 S := fun g ↦ by
    rw [← abelian_heights_eq_of_inj_lem_16 _ (schemesCurvesDef_452 W₁ g) (inj_prop_lem_46 W₁ g) (abelian_heights_eq_lem_1700 W₁ g),
      himage]
  have h_ne_zero_hyp_1574 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (sumProdDef_10 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = sumProdDef_10 S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← abelian_heights_eq_of_inj_lem_6 _ hW (schemesCurvesDef_452 W₁ g) (inj_prop_lem_46 W₁ g) (abelian_heights_eq_lem_1700 W₁ g)
      (abelian_heights_eq_lem_1708 W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, matrixLinearDef_1008 T) = ∑ T ∈ S, matrixLinearDef_1008 T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ inj_prop_lem_46 W₁ g h]
    simp only [abelian_heights_eq_lem_1700]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, matrixLinearDef_1008 T)) *
      prodDef_124 S + C (algebraMap F _ (1 / 2)) * sumProdDef_10 S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * prodDef_124 S
  have h_eq_hyp_8364 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, h_eq_hyp_986,
      h_ne_zero_hyp_1574, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := poly_eq_lem_188 h_eq_hyp_986
  obtain ⟨f₀, hf₀⟩ := poly_eq_lem_188 h_eq_hyp_8364
  refine ⟨φ, f₀, g₀, ?_, h_step_hyp_49662, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, sumDef_264⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : SchemesCurvesStruct92 W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨coeff_ne_zero_of_val_lem, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr coeff_ne_zero_of_val_lem, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := sum_mem_lem_810 S h0 hneg h hu
  rw [abelian_heights_eq_lem_804 hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨abelian_heights_ne_zero_lem_348 S hu, ?_⟩
  rw [sumDef_264]
  have hpx : matrixLinearDef_1008 (Point.some u v h : SchemesCurvesStruct92 W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end Corollaries
