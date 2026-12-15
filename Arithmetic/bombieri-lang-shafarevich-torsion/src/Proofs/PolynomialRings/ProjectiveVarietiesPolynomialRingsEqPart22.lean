import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.CoreArithmetic.MatrixLinearNs368MatrixLinear4
import Proofs.PolynomialRings.CoreArithmeticNs1968IdealPrimeEq

set_option autoImplicit false
namespace ProjectiveVarieties
open SmoothHypersurfaces.CoreArithmeticNs1968 MvPolynomial

theorem polynomial_rings_eq_lem_6348 : CoreArithmeticStruct302 → SmoothHypersurfaces.IsLinIndepMatrixDetLePred → IsValLePred10 → CombinatoricsGraphNs168 := by
  intro matrix_linear_eq_lem_7804 gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := matrix_linear_eq_lem_7804.val_fld_5356 N n d a b E _ _ hF
  obtain ⟨ε, -, prod_eq_of_matrix_sum_lem⟩ := (matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 s N d).1
  have supp_coeff_eq_lem_16 := fun (A : Type) [CommRing A] [Algebra k A] (F : PolynomialRingsNs1434 s N A) D => ((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (mvpoly_poly_supp_ne_zero_lem _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_mem_hyp_2840 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ MatrixLinearNs368.matrixLinearDef_4 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := ideal_prime_eq_zero_lem (MatrixLinearNs368.matrixLinearDef_4 A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : MatrixLinearNs368.matrixLinearDef_4 A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← h_mem_hyp_2840, coeff_map]; rfl
  have lin_indep_exists_lem := hT _ (MatrixLinearNs368.matrixLinearDef_4 A' eA).val.toRingHom (mvpoly_poly_log_height_le_lem_8 d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [complexAnalyticDef_134, coeff_map, prod_eq_of_matrix_sum_lem, prod_eq_of_matrix_sum_lem, cG]; rfl)
  obtain ⟨q, y, sumDef_200, hy⟩ := complex_analytic_eq_lem_98 A' fg
  let _ := (Subalgebra.inclusion (MatrixLinearNs368.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (MatrixLinearNs368.matrixLinearDef_4 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := MatrixLinearNs368.core_arithmetic_eq_lem_236 A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (MatrixLinearNs368.matrixLinearDef_4 A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (tensor_liouville_le_lem_2 A' (D j) (hD j).1)
    (tensor_liouville_le_lem_2 _ (D j) (MatrixLinearNs368.schemes_curves_eq_lem_248 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) lin_indep_exists_lem
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := MatrixLinearNs368.suppSumProdDef A' eA le e0 hi
  have h1 : complexAnalyticDef_134 (φ.comp (Subalgebra.inclusion le') : MatrixLinearNs368.matrixLinearDef_4 A' eA →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d G) = complexAnalyticDef_134 (φ : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [complexAnalyticDef_134, complexAnalyticDef_134, coeff_map, coeff_map, prod_eq_of_matrix_sum_lem, prod_eq_of_matrix_sum_lem]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, complexAnalyticDef_134 (φ.comp (Subalgebra.inclusion le') : MatrixLinearNs368.matrixLinearDef_4 A' eA →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (tensor_liouville_le_lem_2 _ (D j) (MatrixLinearNs368.schemes_curves_eq_lem_248 A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • complexAnalyticDef_134 (φ : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • complexAnalyticDef_134 (φ : A →+* ℂ) (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, complexAnalyticDef_134, coeff_map, prod_eq_of_matrix_sum_lem, supp_coeff_eq_lem_16, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, complexAnalyticDef_134, coeff_map, prod_eq_of_matrix_sum_lem, supp_coeff_eq_lem_16]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => complexAnalyticDef_88 d θ F φ (δ i)).2.2.1 (M.map φ)
  have core_arithmetic_eq_lem_23628 : φ M.det = (M.map φ).det := φ.map_det M
  rw [IsSuppAbsLePred, mul_comm, core_arithmetic_eq_lem_23628, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [sumDef_200, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg SmoothHypersurfaces.matrixDetDef_84 (_root_.funext fun j => ?_))) h7
  simp only [complexAnalyticDef_88]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end ProjectiveVarieties
