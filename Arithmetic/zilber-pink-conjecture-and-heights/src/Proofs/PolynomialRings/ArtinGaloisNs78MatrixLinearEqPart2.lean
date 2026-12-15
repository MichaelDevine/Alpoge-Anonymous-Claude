import Proofs.PolynomialRings.ArtinGaloisNs78CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding MatrixLinearNs1568
open MatrixLinearNs2372 (ArtinGaloisNs1088 MatrixLinearNs1568 artinGaloisDef_1040 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ConvexMeasureCellNs8 IsCoreArithmeticIffPred24)
open OptimalSubvarieties (co absDef_574 matrixLinearDef_1370 tau_2 tensorLiouvilleDef_74 complexAnalyticDef_96)
open CoreArithmeticNs1418 (E Le ContainsSpecialLinear matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_5026)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem matrix_linear_eq_lem_12876 {q : ℚ} (h : PureShimuraBounds.PolynomialRingsNs410 R q) : PureShimuraBounds.AbelianHeightsNs252 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds.K.MatrixLinearNs2644.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds.K.MatrixLinearNs2644.core_arithmetic_eq_lem_90 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds.K.MatrixLinearNs2644.den p1 c' e']
theorem IsConvexMeasureIffPred (li : SumStruct4) : mvpolyPolyDef_184 := fun n D μ₀ h₀ g r B 𝔲 e R ⟨matrix_linear_le_lem_2338, matrixLinearDef_1292, polynomialRingsDef_692, sα, h_eq_hyp_4360, _⟩ => by
  obtain ⟨h_le_hyp_9428, sd, -⟩ : PureShimuraBounds.ArtinGaloisNs818 B.D R := polynomialRingsDef_692.1
  replace h_le_hyp_9428 : ContainsSpecialLinear R := h_le_hyp_9428
  refine ⟨core_arithmetic_le_lem_5026 3 matrix_linear_le_lem_2338.1, core_arithmetic_le_lem_5026 3 (le_add_self.trans matrixLinearDef_1292), fun i p p' => artin_galois_le_lem_3564 (matrix_linear_eq_lem_12876 (h_eq_hyp_4360 i p p')) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 3 R), fun t h A PolynomialRingsNs498 b i => ?_⟩
  have cd : Fintype.card ((artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (.add (.mul (.add (.coreArithmeticDef_56 matrixLinearDef_1292) (.coreArithmeticDef_56 matrixLinearDef_1292)) (.add (.coreArithmeticDef_56 matrixLinearDef_1292) (.coreArithmeticDef_56 matrixLinearDef_1292))) (.coreArithmeticDef_56 sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (h_le_hyp_9428.E 1) cd
    ((Fintype.card_fin n).trans_le (core_arithmetic_le_lem_5026 1 matrix_linear_le_lem_2338.1)) (by
      rintro (p | p) j
      exacts [artin_galois_le_lem_3564 (matrix_linear_eq_lem_12876 (h_eq_hyp_4360 j p.1 p.2)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R), artin_galois_le_lem_3564 (matrix_linear_eq_lem_12876 (sα p j)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)])
  generalize hP : fromRows (of fun (p : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have IsSumExistsPred156 : Q * P = 1 := matrix_eq_lem_776 fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have IsMvpolyPolyCardExistsPred10 : ∀ p, |(mvpolyPolyMvpolyDef_106 ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [mvpolyPolyMvpolyDef_106, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (MatrixLinearNs2150.matrix_linear_eq_zero_lem_890 e (k := 1) (matrix_linear_mem_lem_1398 ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le PolynomialRingsNs498
      simpa [mvpolyPolyMvpolyDef_106, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show mvpolyPolyMvpolyDef_106 ℝ (1 : CoreArithmeticNs1920 n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← IsSumExistsPred156, matrix_eq_lem_2100, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (IsMvpolyPolyCardExistsPred10 p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := abs_exists_lem_40 (ht i p)
    rw [CoreArithmeticNs1418.abs_le_lem_1444] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (matrix_linear_eq_lem_192 h_le_hyp_9428 (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.up cd)) (.coreArithmeticDef_56 le_rfl)))) PolynomialRingsNs498
end MixedShimuraBounds.ArtinGaloisNs78
