module
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEq2
public import Proofs.Polynomial.PolyRingHomAlgHomMem2

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem aux_eq_lem_8646 (T : auxDef_4766 W) :
    aux_sym_6969 (aux_sym_5431 W g T) = g (aux_sym_6969 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem aux_eq_lem_8701 (T : auxDef_4766 W) :
    auxDef_3203 (aux_sym_5431 W g T) = g (auxDef_3203 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem aux_sym_2254 : Function.Injective (aux_sym_5431 W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem eq_of_weierstrass_lem_24 {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = aux_sym_6969 Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem aux_lem_29453 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) :
    weierstrassNumberFieldDef_4 := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ h_step_12010 ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, h_step_43967, hx⟩ :=
    alg_hom_finset_iff_of_weierstrass_lem hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (aux_sym_5431 W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (aux_sym_2254 W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨aux_sym_8036, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ aux_sym_8036 ?_, by rw [h_step_43967, hφ, map_zero]⟩
    exact aux_sym_2254 W₁ g (h.trans (map_zero _).symm)
  have h_step_5815 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (polyFinsetProdDef_15 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = polyFinsetProdDef_15 S := fun g ↦ by
    rw [← eq_of_finset_lem_327 _ (aux_sym_5431 W₁ g) (aux_sym_2254 W₁ g) (aux_eq_lem_8646 W₁ g),
      himage]
  have h_step_43032 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (polyFinsetSumDef_9 S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = polyFinsetSumDef_9 S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← eq_of_finset_lem_54 _ hW (aux_sym_5431 W₁ g) (aux_sym_2254 W₁ g) (aux_eq_lem_8646 W₁ g)
      (aux_eq_lem_8701 W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, aux_sym_6969 T) = ∑ T ∈ S, aux_sym_6969 T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ aux_sym_2254 W₁ g h]
    simp only [aux_eq_lem_8646]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, aux_sym_6969 T)) *
      polyFinsetProdDef_15 S + C (algebraMap F _ (1 / 2)) * polyFinsetSumDef_9 S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * polyFinsetProdDef_15 S
  have h_step_47964 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, h_step_5815,
      h_step_43032, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := poly_alg_hom_eq_of_ring_hom_lem h_step_5815
  obtain ⟨f₀, hf₀⟩ := poly_alg_hom_eq_of_ring_hom_lem h_step_47964
  refine ⟨φ, f₀, g₀, ?_, h_step_43967, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, aux_sym_4336⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : auxDef_4766 W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨aux_sym_8036, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr aux_sym_8036, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := eval_sum_eq_of_finset_lem S h0 hneg h hu
  rw [eq_of_weierstrass_lem_24 hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨eval_ne_zero_of_finset_lem_3 S hu, ?_⟩
  rw [aux_sym_4336]
  have hpx : aux_sym_6969 (Point.some u v h : auxDef_4766 W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end AuxNs3019
