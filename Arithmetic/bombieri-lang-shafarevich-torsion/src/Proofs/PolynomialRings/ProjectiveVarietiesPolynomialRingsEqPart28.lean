import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_6520 : CoreArithmeticStruct302 → IsComplexAnalyticIffPred2 → IsComplexAnalyticEqPred92 → Tangent2 → IsAnalyticDerivSumExistsPred → IsAnalyticDerivSumEqPred → IsDerivSumNeZeroPred → IsTensorLiouvilleEventuallyPred6 := by
  intro matrix_linear_eq_lem_7804 convexMeasureDef_662 gg tg fl polynomial_rings_eq_lem_4466 ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 s N d
  have supp_coeff_eq_lem_16 : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : PolynomialRingsNs1434 s N A) β α,
      (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => ComplexAnalyticNs74 n d a b F, fun _ _ F h => ⟨h.matrix_linear_eq_zero_lem_420, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((convexMeasureDef_662 s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (convexMeasureDef_662 s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ polynomial_rings_eq_lem_2166 hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := matrix_linear_eq_lem_7804.val_fld_5614 N d p E _ (mvpoly_poly_log_height_le_lem_8 d F₀) (fun i => mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).1 β, fun i =>
      (tb E _ (((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420)).1 β⟩) (fun v core_arithmetic_eq_lem_15176 => by
    have e1 : ∑ i, v i • mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ₀ i) F₀) = mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, supp_coeff_eq_lem_16]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, supp_coeff_eq_lem_16]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ polynomial_rings_eq_lem_2166 (e1 ▸ core_arithmetic_eq_lem_15176)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := matrix_linear_eq_lem_7804.val_fld_5356 N n d a b E _ (mvpoly_poly_log_height_le_lem_8 d F₀) polynomial_rings_eq_lem_2166.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : complexAnalyticDef_134 (A.val : A →+* E) (mvpoly_poly_log_height_le_lem_8 d F) = mvpoly_poly_log_height_le_lem_8 d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [complexAnalyticDef_134, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, complexAnalyticDef_134 (A.val : A →+* E) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ i) F)) = mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [complexAnalyticDef_134, coeff_map, supp_coeff_eq_lem_16, supp_coeff_eq_lem_16, coeff_map]
      exact hδ i _
  have lin_indep_exists_lem := h₂ A _ (mvpoly_poly_log_height_le_lem_8 d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v core_arithmetic_eq_lem_15176 => congrFun (h₁ A _ (mvpoly_poly_log_height_le_lem_8 d F) (fun i => mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, abelianHeightsDef_526, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := polynomial_rings_eq_lem_4466 s N n d a b 1 k A F _ Φ lin_indep_exists_lem Metric.isOpen_ball fun x => (hΦ x).1
  replace core_arithmetic_exists_lem_182 := core_arithmetic_exists_lem_182 p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := tor 1 _ _ witt_subspace_eq_lem_336 0 (Metric.mem_ball_self abelianHeightsDef_526) (fun _ => 1) (by
    rw [mvpolyPolyDef_720, core_arithmetic_exists_lem_182, map_sum]
    simpa only [map_smul, complexAnalyticDef_88] using core_arithmetic_eq_lem_15176)
  rw [core_arithmetic_exists_lem_182] at y2
  have polynomial_rings_iff_lem_218 := ((matrix_linear_eq_lem_7804.gen N A _ (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b lin_indep_exists_lem
  exact ga N _ d _ _ _ Y polynomial_rings_iff_lem_218.1 polynomial_rings_iff_lem_218.2.1 core_arithmetic_le_lem_1694 y2

end ProjectiveVarieties
