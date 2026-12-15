import Proofs.ArtinGalois.ArtinGaloisNs678FinPlaceIdeal

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ}

theorem witt_subspace_prop_of_witt_lem_92 {A : CoreArithmeticNs2466 D.n ℚ_[l]} {W : CoreArithmeticNs1920 D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ artin_galois_exists_of_submodule_lem A) : W⁻¹ ∈ artin_galois_exists_of_submodule_lem A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (ArtinGaloisNs896.A.finrank_eq_lem_206 fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (tensor_liouville_eq_lem_620 u).2, one_mulVec]
theorem matrix_linear_eq_lem_192 (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (matrix_linear_eq_lem_9946 : IsDiffLePred) (witt_subspace_eq_lem_654 : IsFinrankNormExistsPred) {C : D.LinearRecurrenceNs6} {k K : AlgClosureLoc10} {y} (R : ArtinGaloisNs2828 C k y) {U t B e ω}
    (G : CoreArithmeticNs4008 D y U t B) (artin_galois_iff_lem_86 : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U)) (F : CoreArithmeticNs638 D U e) {p p'} {v : ArtinGaloisNs2550 p} {v' : ArtinGaloisNs2550 p'} {σ σ' : IsPolynomialRingsEqPred380 k} {E E' x x' w w' val_fld_846 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀) (h' : IsArtinGaloisPropPred68 C y U t v' E' x' w' val_fld_846 δ') (T : MatrixLinearNs862 D 𝔱 B₁ z f d)
    (T' : MatrixLinearNs862 D val_fld_846 B₂ z' f' d') (matrix_deriv_coeff_eq_lem : CombinatoricsGraphAlgNs D.L e (measurableDef_2 e 𝔱)) (ca' : CombinatoricsGraphAlgNs D.L e (measurableDef_2 e val_fld_846)) (complexAnalyticDef_42 : measurableDef_2 e val_fld_846 = measurableDef_2 e (val_fld_846 ⊓ coreArithmeticDef_62 D U)) {h_step_hyp_2390 c₂ : ℕ}
    (deriv_norm_integral_le_lem_2 : D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) h_step_hyp_2390) (ne : l ≠ p) (ne' : l ≠ p') (h_step_hyp_9280 : ¬ l ∣ h_step_hyp_2390) (nd : ¬ l ∣ d) (val_iff_lem_160 : l ^ (c₂ + 3) ∣ N) (cn : R.ArtinGaloisNs2926 N σ' σ)
    (abelian_heights_le_lem_94 : ∀ W, PolynomialRingsNs402 p w W → PolynomialRingsNs756 c₂ (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : ConvexMeasureSitesNs p (3 * N)) (matrixLinearDef_832 : ConvexMeasureSitesNs p' (3 * N))
    {ν : CoreArithmeticNs226 l} {τ : LinearRecurrenceNs94} (supp_coeff_eq_lem_16 : ν.ArtinGaloisNs78 τ) (schemesCurvesDef_850 : τ ∈ IsPolynomialRingsEqPred380 K) (m₀ : IsArtinGaloisMemPred66 D.L e (measurableDef_2 e 𝔱) (measurableDef_2 e 𝔱) τ ω 1) :
    IsArtinGaloisEqPred2136 D.L e (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) ∧ IsArtinGaloisEqPred2136 D.L e (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ IsPolynomialRingsEqPred380 K, ∃ g ∈ MatrixLinearNs974 D.L e,
      IsArtinGaloisMemPred66 D.L e (measurableDef_2 e 𝔱) (measurableDef_2 e val_fld_846) τ ω ((polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹ * g * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) := by
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  obtain ⟨-, -, cm, -⟩ := witt_subspace_eq_lem_2272 e F
  have h_eq_hyp_5744 : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans val_iff_lem_160).mul_left _
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -, h_le_hyp_11112⟩ := core_arithmetic_eq_lem_236 abs_exists_lem_148 st mvpolyPolySuppDef_90 R G artin_galois_iff_lem_86 F s h ne ν.κ
  obtain ⟨W', -, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := core_arithmetic_eq_lem_236 abs_exists_lem_148 st mvpolyPolySuppDef_90 R G artin_galois_iff_lem_86 F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := idealSumDef s1.1.2.1 deriv_norm_integral_le_lem_2 h_step_hyp_9280
  have IsPolynomialRingsLtPred158 := tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1.1
  have coreArithmeticDef_1054 : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, IsPolynomialRingsLtPred158, one_mulVec, and_self]
  have h_le_hyp_3294 := witt_subspace_prop_of_witt_lem_92 complexAnalyticDef_38.1.1.1 complexAnalyticDef_128
  have convexMeasureDef_860 := complexAnalyticDef_38.core_arithmetic_eq_lem_90.mul v2
  obtain ⟨g, g1, g2⟩ := witt_subspace_eq_lem_654 _ D.L _ ⟨_, D.mem⟩ _ π _ ((sumDef_80 _ (val_fld_846 ⊓ coreArithmeticDef_62 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (core_arithmetic_eq_lem_19620 T nd) hπ
    (artin_galois_exists_lem_312 ((witt_subspace_eq_of_fin_place_val_lem st G h).2 _ ((T.ker _).1.2 (matrix_linear_eq_zero_lem_986 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := abelian_heights_le_lem_94 W abelianHeightsDef_260 _ (complexAnalyticDef_128 a m)
      refine ⟨b, ⟨(coreArithmeticDef_1054 b).2 ▸ h_le_hyp_3294 _ i, (matrix_linear_exists_lem_362 T).ge j⟩, ((coreArithmeticDef_1054 (a - b)).2 ▸ norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (coreArithmeticDef_1054 _).1])
    ((norm_iff_lem_82 (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38.1).1 _).trans ((matrixLinearDef_216 (norm_le_lem_736 complexAnalyticDef_38.1).2 _).trans (((norm_iff_lem_82 (norm_nonneg _)).1 (ArtinGaloisNs896.B.linear_recurrence_eq_lem_396 cn _)).trans (norm_le_lem_902 val_iff_lem_160)))))
    (Submodule.map_le_iff_le_comap.2 (core_arithmetic_le_lem_6452 fun b m => mul_mem h_le_hyp_3294 v3 _ (submodule_le_lem_78 m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨core_arithmetic_le_lem_6452 (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (coreArithmeticDef_1054 _).1, matrix_linear_le_lem_1238 b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 convexMeasureDef_860.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine core_arithmetic_le_lem_6452 (S := tensorKronecker D.L a) (fun b j => abs_sum_iff_lem_2.2 ?_) j
        rw [matrix_eq_lem_1910, abs_sum_iff_lem_2.1 (core_arithmetic_le_lem_6452 (S := tensorKronecker D.L (matrix_linear_eq_lem_11738 b)) (fun a m => abs_sum_iff_lem_2.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [matrix_linear_eq_lem_8448, matrix_linear_eq_lem_4550, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrank_eq_lem_206 fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 convexMeasureDef_860.1.1.1).ne_zero j, finrank_eq_lem_20, matrix_linear_exists_lem_362 T]
      refine (Submodule.finrank_mono (s := sumDef_80 l (coreArithmeticDef_62 D U) ⊓ sumDef_80 l 𝔱) (t := sumDef_80 l (𝔱 ⊓ coreArithmeticDef_62 D U)) fun a m => matrix_linear_mem_lem_1264.2 fun φ => ⟨matrix_linear_mem_lem_1264.1 m.2 φ, matrix_linear_mem_lem_1264.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (coreArithmeticDef_62 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq val_fld_846 (coreArithmeticDef_62 D U)
      rw [(witt_subspace_eq_of_fin_place_val_lem st G h).1, matrix_linear_eq_lem_9946 D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(witt_subspace_eq_of_fin_place_val_lem st G h').1] at j
      rw [finrank_eq_lem_20]; omega)
  have gg : ArtinGaloisNs636 D.L ν.κ e g := matrix_linear_eq_lem_8922 g1 (core_arithmetic_le_lem_6452 (S := (matrixLinearDef_426 ν.κ e).toSubmodule.comap (matrixDef_478 D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (matrix_linear_eq_lem_11738 b))) e
    rw [matrix_sum_eq_lem_132]
    refine cm _ (submodule_iff_lem_76.2 fun _ m' => (Submodule.span_le (p := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap (ad D.L ℂ (ν.κ ∘ matrix_linear_eq_lem_11738 b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ matrix_linear_eq_lem_11738 b) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U)
    rw [← matrix_linear_eq_lem_6312 (κ := ν.κ), ← matrix_linear_mem_lem_1728]
    exact submodule_iff_lem_24 (hπ.2.2.2.2 _ (submodule_le_lem_78 m) _ (submodule_le_lem_78 i)))
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := h_le_hyp_11112 _ lv
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := primeSpectrumIdealPrimeDef_4 _ matrixLinearDef_832
  rw [← ArtinGaloisNs896.B.matrix_le_of_prime_lem ν.κ, ← ArtinGaloisNs896.B.matrix_le_of_prime_lem ν.κ]
  refine ⟨x1.absSumDef_22, matrix_linear_eq_lem_4908 core_arithmetic_le_lem_1694.absSumDef_22, τ, schemesCurvesDef_850, _, mul_mem (mul_mem
    (core_arithmetic_le_lem_1694.sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 v2 (norm_sub_rev W' _ ▸ y2 h_eq_hyp_5744)) (complexAnalyticDef_38.sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 x1 (core_arithmetic_le_lem_5742 h_eq_hyp_5744))) ((x1.mul gg).sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 x1 (by
      rw [← mul_sub_one]; exact (matrixLinearDef_216 (sum_eq_lem_1310 _) _).trans (A.norm_exists_lem_256 g1))), ?_⟩
  convert matrix_linear_prop_lem_1398 supp_coeff_eq_lem_16 matrix_deriv_coeff_eq_lem ca' coeff_lt_lem_18 m₀ (convexMeasureDef_860.core_arithmetic_eq_lem_90.mul gg) (complexAnalyticDef_42 ▸ submodule_eq_zero_lem_28 fun b m => ?_) using 1
  · rw [← sum_iff_lem_76 core_arithmetic_le_lem_1694.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 complexAnalyticDef_38.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (tensor_liouville_eq_lem_620 x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 core_arithmetic_le_lem_1694.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, submodule_le_lem_78 m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, submodule_iff_lem_24 ((matrix_linear_exists_lem_362 T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (convexMeasureDef_860.core_arithmetic_eq_lem_90.mul gg).absSumDef_22.2.1, ← mulVec_mulVec, ← matrix_linear_eq_lem_46, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (tensor_liouville_eq_lem_620 convexMeasureDef_860.1.1.1).2, one_mulVec, matrix_linear_eq_lem_6312]
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
