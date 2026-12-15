import Proofs.MatrixLinear.GTensorLiouvilleNs180
import Proofs.CoreArithmetic.GMatrixExists184
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 (artinGaloisDef_1422 L CoreArithmeticNs3092 CoreArithmeticNs3660 MatrixLinearNs1366 CoreArithmeticNs626 ArtinGaloisNs2546 CoreArithmeticNs1448 LinearRecurrenceNs110 submoduleDef_248 sumDef polynomial_rings_eq_of_matrix_lem_166 witt_subspace_eq_lem_2366 complexAnalyticDef_22 matrix_zmod_iff_lem_18 ideal_matrix_prime_iff_lem_2 schemesCurvesDef_320 core_arithmetic_iff_lem_432 CoreArithmeticNs3798 AbelianHeightsNs314 matrixDef_610 IsMatrixIffPred2 matrix_linear_eq_lem_12874)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u : ℕ → AbelianHeightsNs14 (g + r) ℤ}
variable {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L₀ 𝔲 : Sub r}

theorem matrix_linear_eq_lem_9234 (c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    witt_subspace_eq_lem_2272 (coeff_deg_sum_mem_lem (linearRecurrenceDef c a v S)) = CoreArithmeticNs4000.PolynomialRingsNs606 (J (Fin g) ℤ) c (coeff_deg_sum_mem_lem a) (coeff_deg_sum_mem_lem v) (coeff_deg_sum_mem_lem S) := by
  have : witt_subspace_eq_lem_2272 (linearRecurrenceDef c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [linearRecurrenceDef, core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_20586]
  refine (congrArg coeff_deg_sum_mem_lem this).trans ?_
  rw [CoreArithmeticNs4000.PolynomialRingsNs606, ← core_arithmetic_eq_lem_5044]
  ext (i | i | i) (j | j | j) <;> simp [coeff_deg_sum_mem_lem, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem matrix_linear_eq_lem_2328 {X : ℕ → AbelianHeightsNs14 (g + r) ℂ} (h : AbelianHeightsNs314 fun K => witt_subspace_eq_lem_2272 (X K)) : AbelianHeightsNs314 X := by
  have := h.matrix_linear_le_lem_2338 (fun i _ => (matrix_linear_eq_lem_9940 g r).symm i) fun _ j => (matrix_linear_eq_lem_9940 g r).symm j
  simp only [witt_subspace_eq_lem_2272, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem matrix_linear_eq_lem_1132 (c : ℚ) {a : ℕ → AbelianHeightsNs14 g ℚ} {v : ℕ → MatrixLinearNs2262 g r ℚ} {S : ℕ → MatrixLinearNs1734 r ℚ} (h1 : AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (a K))
    (h2 : AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (v K)) (h3 : AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (S K)) : AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (linearRecurrenceDef c (a K) (v K) (S K)) := by
  have := (CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_188 h1 h2 (h2.T.mul (CoreArithmeticNs4000.matrix_eq_lem_2286 fun _ => J (Fin g) ℤ)).mvpoly_poly_eq_lem_14 h3).add
    (core_arithmetic_eq_of_matrix_lem_362 (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine matrix_linear_eq_lem_2328 ((congrArg AbelianHeightsNs314 (funext fun K => ?_)).mpr this)
  rw [matrix_linear_eq_lem_9234, CoreArithmeticNs4000.PolynomialRingsNs606]
  generalize -((coeff_deg_sum_mem_lem (v K))ᵀ * polynomial_rings_eq_of_matrix_lem_166 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, coeff_deg_sum_mem_lem, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem matrix_linear_eq_lem_6872 {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem det_eq_lem_278 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3346 : PolynomialRingsNs1912) (matrix_linear_eq_lem_266 : MatrixLinearNs1854.CombinatoricsGraphNs1000) (val_lt_lem_128 : IsFinrankExistsPred106) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hF : MvpolyPolyIdealStruct148)
    (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (m : TensorLiouvilleStruct16 σ T T' u) (s : PolynomialRingsNs1658 𝔲 T B L₀) : ∃ β B', IsMatrixLinearMemPred2 β ∧ tau_2 (artinGaloisDef_1512 β T') = tau_2 T' ∧ PolynomialRingsNs1658 𝔲 (artinGaloisDef_1512 β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ TensorLiouvilleNs180 (fun K => coeff_deg_sum_mem_lem β * polynomial_rings_eq_of_matrix_lem_166 (u K)) (matrix_linear_prop_of_matrix_lem (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) B L₀))
        (matrix_linear_prop_of_matrix_lem (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12⟩ := CoreArithmeticNs4000.det_eq_lem_278 (schemesCurvesDef_320 l1 m.pure.src)
    (schemesCurvesDef_320 l1 m.pure.tgt) (coreArithmeticDef_210 hF m.pure.src) (coreArithmeticDef_210 hF m.pure.tgt) (IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m) ((abelian_heights_eq_lem_2914 g r).1 _ m.src).2.1
    ((abelian_heights_eq_lem_2914 g r).1 _ m.tgt).2.1 (by rw [CoreArithmeticNs4000.abs_lt_lem_494]; exact ((l1 g).1 _ m.pure.src).2.2.1) CoreArithmeticNs4000.abs_lt_lem_476.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ m.pure.src).1.2.2
      generalize artinGaloisDef_132 (tau_2 T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, CoreArithmeticNs4000.matrix_linear_eq_of_matrix_lem_1010 _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_11750 sqrtNormIntegralDef abelian_heights_eq_lem_2914 m.tgt (one_mem _) b₀ h1
  rw [((sqrtNormIntegralDef g).2.2.1 _).1] at a2
  rw [matrix_mem_lem_142, Matrix.one_mul] at a3 polynomial_rings_le_lem_1128
  have t' : CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T')) B' L₀ := ⟨((core_arithmetic_le_lem_2090 g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (matrix_linear_mem_lem_1510 core_arithmetic_le_lem_2090 m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', matrix_linear_eq_lem_2436 log_sum_prod_exists_lem b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, polynomial_rings_le_lem_1128.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [matrix_lt_lem_48 (a3.trans (show _ = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T' + submoduleMatrixMatrixDef_2 b₀) by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, coeff_deg_sum_mem_lem]))]; exact core_arithmetic_eq_lem_23628
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (matrix_linear_iff_lem_792 m1 s.1).1 hA
  obtain ⟨a', p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_lem_3790 core_arithmetic_le_lem_2090 val_fld_3346 matrix_linear_eq_lem_266 val_lt_lem_128 m.pure a ha
  obtain ⟨x', k, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h12 x hx
  have c1 := fun K => matrix_linear_eq_lem_12478 log_sum_prod_exists_lem (b K) (c K) t (t'.1 _ (schemes_curves_le_lem_428 (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, combinatorics_graph_eq_lem_20 1 (b K) (c K) * combinatorics_graph_eq_lem_20 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((log_sum_prod_exists_lem g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((log_sum_prod_exists_lem g r).1 ℚ).2.1]; simp [matrixLinearDef_962]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), coeff_deg_sum_mem_lem (-X) = -coeff_deg_sum_mem_lem X := fun X => by ext; simp [coeff_deg_sum_mem_lem]
  have abs_lt_lem_418 : ∀ {b : ℕ → MatrixLinearNs2262 g r ℚ} {c : ℕ → MatrixLinearNs1734 r ℚ}, (AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (b K)) → (AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (c K)) →
      AbelianHeightsNs314 fun K => coeff_deg_sum_mem_lem (combinatorics_graph_eq_lem_20 1 (b K) (c K)) := fun p q => matrix_linear_eq_lem_2328 (by simp only [core_arithmetic_eq_lem_12144]; exact CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_562 (core_arithmetic_eq_of_matrix_lem_362 1) p q)
  have mvpoly_poly_card_le_lem_30 := ((abs_lt_lem_418 h_eq_hyp_32 h_step_hyp_48100).mul (matrix_linear_eq_lem_1132 t p2 core_arithmetic_exists_lem_182 (S := fun K => (k K : ℚ) • S)
    (by simp only [matrix_eq_lem_1030, Rat.cast_intCast]; exact (core_arithmetic_eq_of_matrix_lem_362 S).combinatorics_graph_prop_lem k))).mul
      (abs_lt_lem_418 (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact h_eq_hyp_32.mvpoly_poly_eq_lem_14) (by simp only [n1]; exact h_step_hyp_48100.mvpoly_poly_eq_lem_14))
  simp only [← matrix_eq_lem_2252, c1] at mvpoly_poly_card_le_lem_30
  simp only [mul_assoc, c2, mul_one] at mvpoly_poly_card_le_lem_30
  have matrixLinearDef_184 := fun K => t'.2.2.1 _ (schemes_curves_le_lem_428 (p1 K)) _ (h_dvd_hyp_98 K).1
  refine ⟨_, fun K => (matrix_linear_iff_lem_792 m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (witt_subspace_eq_lem_336 K) (matrixLinearDef_184 K)) (B'.smul_mem t (h_dvd_hyp_98 K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (h_dvd_hyp_98 K).1 _ (witt_subspace_eq_lem_336 K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (h_dvd_hyp_98 K).1 _ (matrixLinearDef_184 K))))
      (L₀.smul_mem _ (h_dvd_hyp_98 K).2), rfl⟩, mvpoly_poly_card_le_lem_30, ?_⟩
  have CoreArithmeticNs3744 : CoreArithmeticNs3798 fun K => coeff_deg_sum_mem_lem (combinatorics_graph_eq_lem_20 1 b₀ c₀) * polynomial_rings_eq_of_matrix_lem_166 (u K) - coeff_deg_sum_mem_lem (combinatorics_graph_eq_lem_20 1 (b K) (c K)) * reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (polynomial_rings_eq_of_matrix_lem_166 (d K)) :=
    core_arithmetic_lt_lem_882 (h_step_hyp_13094.congr fun K _ => (matrix_eq_lem_2044 _ _ _ _).trans (by
      rw [core_arithmetic_eq_lem_12144, core_arithmetic_eq_lem_12144, core_arithmetic_eq_lem_20586, matrix_mem_lem_142]; rfl))
  have E2 : CoreArithmeticNs3798 fun K => reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (polynomial_rings_eq_of_matrix_lem_166 (d K)) * coeff_deg_sum_mem_lem (linearRecurrenceDef t a x S) -
      coeff_deg_sum_mem_lem (linearRecurrenceDef t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (polynomial_rings_eq_of_matrix_lem_166 (d K)) :=
    core_arithmetic_lt_lem_882 ((matrix_linear_ne_zero_lem_334 t (coeff_deg_sum_mem_lem a) (fun K => coeff_deg_sum_mem_lem (a' K)) (coeff_deg_sum_mem_lem S) (by simp only [← matrix_linear_exists_lem_938]; exact core_arithmetic_ne_zero_lem_70)).congr fun K _ =>
      (matrix_eq_lem_2044 _ _ _ _).trans (by rw [matrix_linear_eq_lem_9234, matrix_linear_eq_lem_9234, core_arithmetic_eq_lem_20586, matrix_eq_lem_1030, Rat.cast_intCast]; rfl))
  refine (((CoreArithmeticNs3744.mul (core_arithmetic_eq_of_matrix_lem_362 (linearRecurrenceDef t a x S))).core_arithmetic_prop_lem_12 (mvpoly_poly_card_le_lem_30.submodule_mem_of_ideal_lem_20 CoreArithmeticNs3744)).add ((abs_lt_lem_418 h_eq_hyp_32 h_step_hyp_48100).submodule_mem_of_ideal_lem_20 E2)).congr fun K _ => ?_
  have := congrArg coeff_deg_sum_mem_lem (c1 K)
  rw [matrix_eq_lem_2252, matrix_eq_lem_2252] at this
  exact matrix_linear_eq_lem_6872 this
theorem matrix_linear_prop_lem_778 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3346 : PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (g1 : IsArtinGaloisExistsPred268) (matrix_linear_eq_lem_266 : MatrixLinearNs1854.CombinatoricsGraphNs1000) (val_lt_lem_128 : IsFinrankExistsPred106) (m1 : IsMatrixLinearIffPred110)
    (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (hF : MvpolyPolyIdealStruct148) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (ga : IsTensorLiouvilleExistsPred28) (g2 : IsComplexAnalyticExistsPred44)
    (coreArithmeticDef_2204 : IsMatrixExistsPred112) : IsTensorLiouvilleMemPred4 := by
  intro g r
  have main : ∀ σ (T T' : ArtinGaloisNs1088 (g + r)) u (𝔲 : Sub r), TensorLiouvilleStruct16 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      finrankDef_12 (tensorLiouvilleDef_70 𝔲 T') T' ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T ∧ (finrankDef_12 (tensorLiouvilleDef_70 𝔲 T) T ≤ finrankDef_12 (tensorLiouvilleDef_70 𝔲 T') T' →
        TensorLiouvilleNs180 (fun K => polynomial_rings_eq_of_matrix_lem_166 (u K)) (matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T)) (matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, IsMatrixLinearMemPred2 α → X ∈ absDef_574 g r → artinGaloisDef_1512 α X ∈ absDef_574 g r ∧ finrankDef_12 (tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 α X)) (artinGaloisDef_1512 α X) = finrankDef_12 (tensorLiouvilleDef_70 𝔲 X) X ∧
        (∀ A ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 X), α * A * α⁻¹ ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 α X))) ∧
        ∀ A ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 α X)), α⁻¹ * A * α ∈ matrix_linear_prop_of_matrix_lem (tensorLiouvilleDef_70 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := val_fld_2816 g r α p
      have a := ((val_fld_1812 g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((val_fld_5106 g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((val_fld_2816 g r _ c0).2.2.2 _ (tensorLiouvilleDef_70 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (det_eq_lem_210 p).2, one_mul, mul_assoc, (det_eq_lem_210 p).2, mul_one]).2.1 A h
        (((val_fld_5106 g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (val_fld_4138 g r T m.src).1
    have pα := matrix_linear_eq_lem_2436 log_sum_prod_exists_lem b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, abs_exists_lem_148, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := combinatoricsGraphDef core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 a1 hu w
    obtain ⟨γ, B', h_eq_hyp_904, t1, s', t2, matrix_linear_le_lem_2088⟩ := det_eq_lem_278 l1 sqrtNormIntegralDef core_arithmetic_le_lem_2090 val_fld_3346 matrix_linear_eq_lem_266 val_lt_lem_128 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hF mvpoly_poly_eq_lem_1986 m₁ s
    obtain ⟨-, c2, -, combinatoricsGraphDef_634⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, core_arithmetic_le_lem_3474⟩ := mv h_eq_hyp_904 m₁.tgt
    obtain ⟨f1, f2⟩ := artin_galois_iff_lem_486 core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 d1 s'
    have linear_recurrence_eq_lem_228 := (artin_galois_iff_lem_486 core_arithmetic_le_lem_2090 m1 val_fld_5106 val_fld_4138 a1 s).2
    have linear_recurrence_eq_lem_836 := (congrArg sd t1).trans (val_lt_lem_128 g σ _ _ _ m₁.pure).1
    have linear_recurrence_eq_lem_360 : finrankDef_12 (tensorLiouvilleDef_70 𝔲 _) (artinGaloisDef_1512 γ (artinGaloisDef_1512 β T')) ≤ finrankDef_12 _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at linear_recurrence_eq_lem_228 matrix_linear_le_lem_2088
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← coreArithmeticDef_8 sqrtNormIntegralDef core_arithmetic_le_lem_2090 complex_analytic_eq_lem_634 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_5106 val_fld_2816 val_fld_4138 d1 hu s' (by omega)] at matrix_linear_le_lem_2088
    exact matrix_linear_prop_lem_642 (det_eq_lem_210 pα).1 (det_eq_lem_210 pβ).1 (matrix_linear_eq_lem_4302 abs_exists_lem_148) (matrix_linear_prop_lem_642 (α := 1) (α' := 1) (one_mul 1) (det_eq_lem_210 h_eq_hyp_904).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [matrix_mem_lem_142, witt_subspace_eq_lem_2366]⟩⟩) matrix_linear_le_lem_2088 (fun A h => by simpa using h) core_arithmetic_le_lem_3474) a3 combinatoricsGraphDef_634
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((coreArithmeticDef_2204 g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, matrix_linear_prop_lem_396 m.core_arithmetic_ne_zero_lem_468 hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end OptimalSubvarieties.G
