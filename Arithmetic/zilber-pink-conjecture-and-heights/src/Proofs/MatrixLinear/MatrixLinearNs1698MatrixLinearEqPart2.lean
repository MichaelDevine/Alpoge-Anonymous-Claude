import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.MatrixLinear.MatrixLinearNs1698ProdExistsMatrix
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3552
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem matrix_linear_eq_lem_1878 : Ext → IsAbsExistsPred208 → IsSubmoduleIffPred28 → IsSubmoduleMatrixIffPred → IsMatrixExistsPred172 → IsMatrixLinearExistsPred652 := by
  intro E hO hR hS hK g r R₀ h_le_hyp_9428 hg hr
  obtain ⟨h_mem_hyp_3274, IsCoreArithmeticLePred324, hO⟩ := hO r R₀ h_le_hyp_9428 hr
  obtain ⟨matrixDef_284, IsConvexMeasureLtPred50, hR⟩ := hR g r R₀ h_le_hyp_9428 hg hr
  obtain ⟨cS, artinGaloisDef_1354, hS⟩ := hS g r R₀ h_le_hyp_9428 hg hr
  have mvpoly_poly_eq_lem_1986 := CoreArithmeticNs272.polynomial_rings_eq_lem_6.pow matrixDef_284
  have polynomial_rings_eq_lem_4406 := ((CoreArithmeticNs272.const 2).mul (CoreArithmeticNs272.polynomial_rings_eq_lem_6.pow h_mem_hyp_3274)).mul (mvpoly_poly_eq_lem_1986.mul mvpoly_poly_eq_lem_1986)
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := (((((CoreArithmeticNs272.const 2).mul polynomial_rings_eq_lem_4406).mul polynomial_rings_eq_lem_4406).add ((mvpoly_poly_eq_lem_1986.add (CoreArithmeticNs272.const 2)).pow cS)).add CoreArithmeticNs272.polynomial_rings_eq_lem_6).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 11) h_le_hyp_9428 (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine ⟨c, complexAnalyticDef_134, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, val_fld_5106, val_fld_2816, val_fld_4138⟩ := E.artin_galois_le_lem_818
  obtain ⟨D₀, χ, h_step_hyp_42042, h_step_hyp_2722, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, PolynomialRingsNs2250, pj, hB⟩ := hR (tau_2 T) mm.src.2 B Y t.2.2.1 fun w h => matrix_linear_mem_of_submodule_matrix_lem_44 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (submoduleMatrixMatrixDef_2 w)) _ (fun a x => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [MatrixLinearNs1842.G.matrix_eq_lem_2582] at this) _ (((val_fld_4138 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_step_hyp_25170, B', core_arithmetic_le_lem_4580, st, s1, s2, hB'⟩ := hS (tau_2 T') mm.tgt.2 D P' pj'
  obtain ⟨matrix_linear_mem_lem_1776, k⟩ := matrix_linear_eq_zero_of_matrix_lem_110 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_hyp_42042.ne'
  have hq : ∀ X : MatrixLinearNs1734 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℚ) (ho ℚ X x)
  have prop_fld_1972 : ∀ X : MatrixLinearNs1734 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have IsMatrixSumEqPred2 : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, (matrixDef_206 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, SchemesCurvesNs450 D P' a → SchemesCurvesNs450 D P' b → matrixDef_206 ℚ a b ∈ L := fun a b x y =>
    prop_fld_1972 _ (IsMatrixSumEqPred2 a b) fun i j => matrix_linear_mem_lem_1776 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, matrix_linear_le_lem_238⟩ : ∃ pr : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, (∀ w, SchemesCurvesNs450 D P' (pr w)) ∧
      (∀ w, MatrixLinearNs98 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, CoreArithmeticNs3878 1 w → CoreArithmeticNs3878 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • MatrixLinearNs98 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact matrix_linear_prop_of_matrix_lem_136 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, MatrixLinearNs98 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact core_arithmetic_eq_of_matrix_lem_574 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (val_fld_4138 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, core_arithmetic_exists_lem_154⟩ := matrix_linear_eq_lem_11750 E (one_mem _) p hs mm.tgt
  have val_lt_lem_128 := (val_fld_2816 g r _ (matrix_linear_mem_lem_1944 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from MatrixLinearNs1842.G.matrix_eq_lem_2794, Matrix.one_mul] at v1 core_arithmetic_exists_lem_154
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 p s) T' = T₁ at hw n₁ v1 core_arithmetic_exists_lem_154 val_lt_lem_128
  have a₁ := ((val_fld_5106 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (val_fld_4138 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, core_arithmetic_eq_lem_15176, hss⟩ := ((val_fld_4138 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, linearRecurrenceDef (c : ℚ) 0 (v + (c : ℚ) • p) (X + matrixDef_206 ℚ p v + (2 * c : ℚ) • s) ∈ OptimalSubvarieties.submoduleDef_14 T₁ →
      linearRecurrenceDef (c : ℚ) 0 v X ∈ tensorLiouvilleDef_70 ⊥ T' := fun c v X h => (val_lt_lem_128 _).2 (by
    rw [core_arithmetic_eq_lem_15342 E (one_mem _) p hs c MatrixLinearNs1842.G.tendsto_sum_mem_lem_12]
    simpa [core_arithmetic_eq_lem_25068, tensorLiouvilleDef_70] using le_sup_left (b := subsetEqualIndicator g ⊥) h)
  have h_eq_hyp_9048 : submoduleAbsDef_2 (OptimalSubvarieties.submoduleDef_14 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)) := fun v h => (hB' v).2 (matrix_linear_iff_of_matrix_lem_26.2
    (sub_eq_zero.1 (Matrix.ext fun i j => matrix_linear_eq_zero_lem_630 fun N MatrixLinearNs996 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-matrixDef_206 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((matrix_linear_iff_lem_86 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N MatrixLinearNs996
      obtain ⟨x, hx⟩ := (matrix_eq_lem_202.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : core_arithmetic_eq_lem_192 (OptimalSubvarieties.submoduleDef_14 T₁) ≤ L := fun S h => prop_fld_1972 S (t₁.2.1 S h) fun i j => matrix_linear_eq_zero_lem_630 fun N MatrixLinearNs996 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((matrix_linear_iff_lem_86 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N MatrixLinearNs996
    simpa using e _ (hχ i j).2.2.2
  have matrixLinearDef_936 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [matrix_linear_eq_zero_lem_718, IsConvexMeasureLtPred] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at matrixLinearDef_936
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have IsFinrankHasSumSumExistsPred : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← primeSpectrumIdealPrimeSpectrumDef_10, map_sub]; abel
  have abs_lt_lem_58 : CoreArithmeticNs3878 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := matrixLinearDef_936 1 one_pos
    have := ((hb.discr_finrank_dvd_lem pj.1 (one_dvd _)).core_arithmetic_prop_lem_12 (matrix_linear_le_lem_238 b hb)).add ((hz.core_arithmetic_eq_lem_300 pj.1).discr_finrank_dvd_lem pj.1 (by simp))
    nth_rewrite 1 [IsFinrankHasSumSumExistsPred b z 1 e] at this
    simpa using this
  have polyDef_4 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, zmodDef_180⟩ : ∃ X, -((2 : ℚ) • s) + matrixDef_206 ℚ (-p) w = X := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_17984 : X.IsSymm := zmodDef_180 ▸ (hs.smul _).neg.add (IsMatrixSumEqPred2 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_step_hyp_22114 : CoreArithmeticNs3878 (D * D) Ω := eΩ ▸ matrix_eq_lem_202.2 ⟨polyDef_4, fun i j => by
    obtain ⟨q, q0, V, coreArithmeticDef_2818⟩ := prod_exists_of_matrix_lem (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := matrixLinearDef_936 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.discr_finrank_dvd_lem polyDef_4 (one_dvd _)).add ((((CoreArithmeticNs3878.int V).matrixLinearDef_962 hz).core_arithmetic_eq_lem_300 pj.1).discr_finrank_dvd_lem polyDef_4 (by simp))).core_arithmetic_prop_lem_12
      (abs_lt_lem_58.matrixLinearDef_962 (matrix_linear_le_lem_238 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + matrixDef_206 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • matrixDef_206 ℚ (V.map Int.cast) z - matrixDef_206 ℚ w (pr b)) -
        matrixDef_206 ℚ (pr (-p)) (pr b) := by
      rw [← zmodDef_180, coreArithmeticDef_2818]
      exact artin_galois_eq_lem_3740 (IsFinrankHasSumSumExistsPred b z q e) primeSpectrumIdealPrimeSpectrumDef_10 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, matrix_linear_mem_lem_1776 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, supp_coeff_eq_lem_16, mvpoly_poly_eq_lem_1066⟩ : ∃ c₀ : MatrixLinearNs1734 r ℚ, c₀.IsSymm ∧ CoreArithmeticNs3878 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_step_hyp_22114.core_arithmetic_eq_lem_300 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X core_arithmetic_eq_lem_17984)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_eq_hyp_4692 := ((E.fr.hL2 g).2.1 γ).1
  have h_eq_hyp_4684 := SymplecticGroup.mem_iff'.1 h_eq_hyp_4692
  have det_eq_lem_342 : CoreArithmeticNs1322 h_step_hyp_25170 B' L := ⟨core_arithmetic_le_lem_4580.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_eq_hyp_4692)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_eq_hyp_4692)] at y ⊢
    change matrixLinearDef_1464 _ _ ∈ L
    rw [matrix_linear_eq_lem_12038 (h_eq_hyp_4684.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, linear_recurrence_exists_lem_6⟩ := matrix_linear_eq_lem_11750 E h_eq_hyp_4692 (combinatoricsGraphDef_32 γ.1 * -w) sc.neg mm.tgt
  have sumDef_200 : polynomial_rings_eq_lem_2610 T' + coreArithmeticDef_926 ℝ (-w) ∈ submoduleMatrixSubmoduleDef ℝ (B'.comap (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1))) := by
    have := add_mem (submodule_ne_of_matrix_lem h_eq_hyp_9048 core_arithmetic_eq_lem_15176) (submodule_matrix_mem_lem_40 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show submoduleMatrixMatrixDef_2 p = coreArithmeticDef_926 ℝ p from rfl, ← MatrixLinearNs1842.G.matrix_eq_lem_2126, show p + pr (-p) = -w by rw [← primeSpectrumIdealPrimeSpectrumDef_10]; abel] at this
  have witt_subspace_eq_lem_336 : submoduleMatrixMatrixDef_2 (combinatoricsGraphDef_32 γ.1 * -w) = toR (combinatoricsGraphDef_32 γ.1) * coreArithmeticDef_926 ℝ (-w) := MatrixLinearNs1842.G.matrix_eq_lem_2582 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_step_hyp_25170, B', matrix_linear_mem_lem_1944 E h_eq_hyp_4692 _ sc.neg, core_arithmetic_prop_lem_1646 ((CoreArithmeticNs3878.int γ.1).discr_finrank_dvd_lem supp_coeff_eq_lem_16.1 (one_dvd _))
    (((CoreArithmeticNs3878.int γ.1).mul abs_lt_lem_58.mvpoly_poly_eq_lem_14).discr_finrank_dvd_lem supp_coeff_eq_lem_16.1 ⟨2 * D₀ * D, by ring⟩) supp_coeff_eq_lem_16.mvpoly_poly_eq_lem_14,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨det_eq_lem_342, matrix_linear_eq_of_matrix_lem_1150 s1 up, matrix_linear_eq_of_matrix_lem_1150 s2 up, matrix_linear_eq_of_matrix_lem_1150 t.2.2.2 (by omega)⟩, ((val_fld_4138 g r _ n₂).2.1 _ _ _ det_eq_lem_342).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact core_arithmetic_le_lem_4580, ?_, ?_⟩⟩
  · rw [v2, witt_subspace_eq_lem_336, ← Matrix.mul_add]
    exact matrix_linear_mem_of_submodule_matrix_lem_44 (mulLeftLinearMap _ ℝ (toR (combinatoricsGraphDef_32 γ.1))) _ (fun a x => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (U := B') (A := combinatoricsGraphDef_32 γ.1 * a) x
      rwa [MatrixLinearNs1842.G.matrix_eq_lem_2582] at this) _ sumDef_200
  · have mvpoly_poly_eq_lem_1986 : matrixDef_206 ℝ (coreArithmeticDef_926 ℝ (pr (-p))) (polynomial_rings_eq_lem_2610 T' + coreArithmeticDef_926 ℝ (-w)) ∈ submoduleMatrixSubmoduleDef ℝ L := matrix_linear_mem_of_submodule_matrix_lem_44 (matrixDef_206 ℝ _) _
      (fun a x => matrix_iff_lem_162 (K := ℝ) _ a ▸ submodule_matrix_mem_lem_40 (bL _ a (r1 _) ((hB' a).1 x))) _ sumDef_200
    have polynomial_rings_eq_lem_4406 := add_mem (submodule_ne_of_matrix_lem lL hss) (MatrixLinearNs1842.G.matrix_linear_iff_of_submodule_matrix_lem.2 (add_mem (submodule_matrix_mem_lem_40 (K := ℝ) mvpoly_poly_eq_lem_1066) (Submodule.smul_mem _ (2 : ℝ)⁻¹ mvpoly_poly_eq_lem_1986)))
    have polynomial_rings_eq_lem_3516 : matrixLinearDef_962 (toR (combinatoricsGraphDef_32 γ.1) * coreArithmeticDef_926 ℝ (-w)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T') = matrixDef_206 ℝ (coreArithmeticDef_926 ℝ (-w)) (polynomial_rings_eq_lem_2610 T') :=
      (matrix_linear_eq_lem_12038 (k := 1) (by
        have := congrArg (coreArithmeticDef_926 ℝ) h_eq_hyp_4684
        rw [MatrixLinearNs1842.G.matrix_eq_lem_2582, MatrixLinearNs1842.G.matrix_eq_lem_2582, MatrixLinearNs1842.G.abs_lt_lem_436] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [linear_recurrence_exists_lem_6, witt_subspace_eq_lem_336, polynomial_rings_eq_lem_3516, artin_galois_eq_lem_7932 primeSpectrumIdealPrimeSpectrumDef_10 zmodDef_180, ← add_assoc, ← core_arithmetic_exists_lem_154]
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_eq_lem_2582 matrix_eq_lem_1316 matrix_eq_lem_770 abs_lt_lem_436 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 IsSubmoduleAbsSubmoduleExistsPred10 MatrixLinearNs1146 IsMatrixLinearSubsetPred2 MatrixLinearNs718 matrixLinearDef_444 submodule_iff_lem_122 matrix_abs_lt_lem_74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem matrix_linear_eq_lem_9922 (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48) : Ext → IsMatrixLinearExistsPred586 → IsMvpolyPolyExistsPred176 → IsMatrixLinearExistsPred56 := by
  intro E hS hD g r R₀ hR hg hr
  have F : MatrixLinearNs718 := ⟨E.fr.val_fld_5668, E.fr.hL2, E.artin_galois_le_lem_818.1, E.artin_galois_le_lem_818.2.1, E.artin_galois_le_lem_818.2.2.1, E.artin_galois_le_lem_818.2.2.2.1, E.artin_galois_le_lem_818.2.2.2.2.1, E.artin_galois_le_lem_818.2.2.2.2.2.1, val_fld_3294, val_fld_146⟩
  obtain ⟨cS, artinGaloisDef_1354, hS⟩ := hS g R₀ hR hg
  have polynomial_rings_eq_lem_3520 := (((CoreArithmeticNs3538.const (Fintype.card (artinGaloisDef_1040 g))).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).add (((CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow 2).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow cS)).add CoreArithmeticNs3538.polynomial_rings_eq_lem_6
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((polynomial_rings_eq_lem_3520.pow 9).add (((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_3520).mul polynomial_rings_eq_lem_3520).mul ((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨c, complexAnalyticDef_134, fun X T m ⟨γ, N, hγ, hN, matrix_linear_le_lem_368⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_step_hyp_31182, matrix_linear_le_lem_2338, complexAnalyticDef_42, e0, C⟩ := matrix_linear_exists_lem_574 E F (F.matrix_linear_mem_lem_830 m hγ).1 matrix_linear_le_lem_368
  obtain ⟨k, convex_measure_eq_lem_6468, α, s, ⟨D, A, CoreArithmeticNs646, PolynomialRingsNs2250, mvpoly_poly_card_le_lem_30, eA⟩, e⟩ := hS _ ε matrix_linear_le_lem_2338 complexAnalyticDef_42 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le convex_measure_eq_lem_6468
  have dg : (diagonal fun i : artinGaloisDef_1040 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← core_arithmetic_eq_lem_9026 k g₁, mul_add, tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _), tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans tensor_liouville_eq_lem_944) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (artinGaloisDef_1040 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_step_hyp_8440, B₁, eT, t, r1⟩ := matrix_linear_exists_of_card_lem_4 E F hD (P := P) C s e CoreArithmeticNs646
    (MatrixLinearNs1146.up (show MatrixLinearNs1146 ((N ^ 2 + 2) ^ cS) _ from ⟨A, mvpoly_poly_card_le_lem_30, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := matrix_linear_mem_lem_1944 E s (0 : OptimalSubvarieties.MatrixLinearNs2262 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, combinatorics_graph_eq_lem_20 α 0 0 * β * combinatoricsGraphDef_32 γ.1,
    _, T₀, m₀, T₁, m₁, h_step_hyp_8440, B₁, _, matrix_linear_eq_lem_7362 (matrix_linear_eq_lem_7362 p pβ) (F.polynomialRingsDef_1072 hγ),
    ((core_arithmetic_prop_lem_1646 ⟨CoreArithmeticNs646, A, eA⟩ (matrix_lt_lem_132 CoreArithmeticNs646) (matrix_lt_lem_132 CoreArithmeticNs646)).mul h_step_hyp_31182).mul (CoreArithmeticNs3878.int γ.1), ?_, ?_, matrix_linear_prop_of_submodule_lem_6 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : AbelianHeightsNs14 0 ℚ) 0, tensor_liouville_eq_lem_944, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have MatrixLinearNs996 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have CoreArithmeticNs2152 := MatrixLinearNs996.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change artinGaloisDef_1512 _ T = _
    rw [((F.val_fld_1812 _ r T m).2.2.2 _ (F.polynomialRingsDef_1072 hγ)).2.2 _ (matrix_linear_eq_lem_7362 p pβ), ← F.matrix_linear_eq_lem_6006,
      ((F.val_fld_1812 _ r _ (F.matrix_linear_mem_lem_830 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem matrix_linear_eq_lem_7396 : Ext → IsComplexAnalyticExistsPred44 → CardStruct → IsMatrixLinearExistsPred176 → IsMatrixLinearExistsPred652 → IsMvpolyPolyExistsPred176 → IsMatrixLinearExistsPred56 → IsFinrankExistsPred68 → IsFinrankExistsPred90 → IsMatrixLinearEqPred224 → MatrixLinearNs1842.IsFinrankExistsPred56 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, coreArithmeticDef_2492, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.polynomial_rings_prop_lem_952.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, complexAnalyticDef_48, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! mvpoly_poly_eq_lem_1628 IsConvexMeasureLtPred50 hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! artinGaloisDef_1328 bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! IsZmodLePred10 bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, mvpoly_poly_eq_lem_1986, h1⟩ : ∃ c1 ≤ CoreArithmeticNs1418.E 13 R₀, ∀ a ≤ g, mvpoly_poly_eq_lem_1628 a + artinGaloisDef_1328 a + IsZmodLePred10 a + cH + Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := IsConvexMeasureLtPred50 a ha
      have core_arithmetic_le_lem_5742 := bL a ha
      have core_arithmetic_le_lem_5916 := bQ a ha
      have core_arithmetic_le_lem_306 := ha.trans hg
      exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 12) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))⟩
  have polynomial_rings_eq_lem_6492 := (CoreArithmeticNs3538.polynomial_rings_eq_lem_6.add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow cN
  have polynomial_rings_eq_lem_934 := (polynomial_rings_eq_lem_6492.add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c1
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((((CoreArithmeticNs3538.const c1).mul (polynomial_rings_eq_lem_934.mul (polynomial_rings_eq_lem_934.add CoreArithmeticNs3538.mvpoly_poly_eq_lem))).add (polynomial_rings_eq_lem_934.mul polynomial_rings_eq_lem_934)).add
    ((((polynomial_rings_eq_lem_6492.mul polynomial_rings_eq_lem_934).add ((polynomial_rings_eq_lem_934.add polynomial_rings_eq_lem_6492).add (((CoreArithmeticNs3538.mvpoly_poly_eq_lem.add CoreArithmeticNs3538.polynomial_rings_eq_lem_6).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c1))).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c1)).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  clear IsConvexMeasureLtPred50 bL bQ bN complexAnalyticDef_48 mvpoly_poly_eq_lem_1986
  refine ⟨c, complexAnalyticDef_134, fun X T k _ y PolynomialRingsNs1210 hT IsConvexMeasureLePred102 => ?_⟩
  clear complexAnalyticDef_134 hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, PolynomialRingsNs2250, eα, t, ad, core_arithmetic_eq_lem_15176, ins⟩ := hN X T hT.1 IsConvexMeasureLePred102
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, tac_step_4⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, h_step_hyp_16760⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, h_step_hyp_55870⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change artinGaloisDef_1512 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, coreArithmeticDef_2286, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad core_arithmetic_eq_lem_15176
  have := p₂.2.1
  have := sum_exists_of_lin_indep_lem k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl PolynomialRingsNs2250 (by omega)
  have core_arithmetic_eq_lem_20322 := up X Y (mvpoly_poly_eq_lem_1628 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X PolynomialRingsNs1210).2
  beta_reduce at hX
  have matrix_linear_eq_zero_lem_172 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 core_arithmetic_eq_lem_20322 matrix_linear_eq_zero_lem_172 hX1
  refine ⟨g₀, by omega, T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_step_hyp_18052 𝔲 Z hu z val_lt_lem_128 h_step_hyp_45886 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ mvpoly_poly_eq_lem_1628 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have sumDef_200 := log_height_le_lem_88 y
    have a := ((h0.1 _ _).2.2.2 k y (supp_abs_ne_lem (coreArithmeticDef_2492 _ r M _ _ tac_step_4) hT.1) hT.2.2).1
    have a₁ : absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : absDef_560 (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (tensorLiouvilleDef_74 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (supp_abs_ne_lem (coreArithmeticDef_2492 _ r M _ _ h_step_hyp_16760) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (tensorLiouvilleDef_74 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have CoreArithmeticNs3124 := artin_galois_le_lem_3668 nb
  obtain ⟨n₁, s1, s2, witt_subspace_eq_lem_2272, -⟩ := shift E m₁ coreArithmeticDef_2286.neg
  have h_eq_hyp_3638 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S coreArithmeticDef_2286
  have h_step_hyp_57252 : OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) (T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ (-S)) := ((E.artin_galois_le_lem_818.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ core_arithmetic_eq_lem_15176, by rwa [witt_subspace_eq_lem_2272, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_le_hyp_6934⟩ := gc _ r M M0 tac_step_4.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_step_hyp_32190⟩ := gc _ r M M0 h_step_hyp_16760.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_step_hyp_55870.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) _ n₁
  obtain ⟨γ, h_eq_hyp_904, h_step_hyp_51718, rfl⟩ := matrix_linear_exists_lem_1162 E (coreArithmeticDef_2492 _ r M _ _ tac_step_4) h_le_hyp_6934 val_lt_lem_128
  obtain ⟨γ₀, h_step_hyp_19004, h_step_hyp_19424, e₀⟩ := matrix_linear_exists_lem_1162 E (coreArithmeticDef_2492 _ r M _ _ h_step_hyp_16760) h_step_hyp_45886 h_step_hyp_32190
  have h_eq_hyp_3066 := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ h_step_hyp_19004 matrix_linear_mem_lem_692 h_step_hyp_19424 (PolynomialRingsNs244.matrix_eq_lem_1702 ▸ CoreArithmeticNs3878.int 1) (artin_galois_eq_lem_4930 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_eq_hyp_3066
  obtain ⟨tensorLiouvilleDef_56, mk₂, -⟩ := ((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ (((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (matrix_linear_le_lem_12 r)
  change TensorLiouvilleStruct16 σ (core_arithmetic_eq_lem_10620 _ _) (core_arithmetic_eq_lem_10620 _ _) _ at mk₂
  rw [h_eq_hyp_3638, ← eα] at mk₂
  obtain ⟨β, pβ, abs_exists_lem_148, eβ⟩ := g2 _ r σ T U _ u tensorLiouvilleDef_56 α pα mk mk₂
  obtain ⟨u', -, val_eq_of_prime_lem_22⟩ := ((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_step_hyp_25170, B', h_step_hyp_12172, h_step_hyp_29364, h_step_hyp_52766, t', core_arithmetic_le_lem_4580⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t h_step_hyp_57252
  obtain ⟨β₂, h_step_hyp_54508, h_step_hyp_38060, h_step_hyp_38084⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_step_hyp_12172 h_step_hyp_29364
  have h_eq_hyp_9260 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ artinGaloisDef_1328 g₁ + Y) _ 𝔨 B h_step_hyp_25170 B' L 𝔲 (matrix_linear_prop_of_submodule_lem_6 t (Nat.le_add_left _ _))
    (matrix_linear_prop_of_submodule_lem_6 t' (Nat.le_add_right _ _)) h_step_hyp_57252 core_arithmetic_le_lem_4580 hu (h_eq_hyp_3638.symm ▸ ins) h_eq_hyp_3066
  rw [h_eq_hyp_3638, ← eα, ← h_step_hyp_38084, eβ, ← ((E.artin_galois_le_lem_818.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_step_hyp_54508] at h_eq_hyp_9260
  have h_step_hyp_1062 := matrix_linear_eq_lem_7362 h_step_hyp_54508 pβ
  have h_step_hyp_32790 := (E.artin_galois_le_lem_818.2.2.2.2.2.1 _ r _ h_step_hyp_1062).1
  have h_eq_hyp_1736 := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_linear_eq_lem_7362 h_eq_hyp_904 h_step_hyp_32790) (E.artin_galois_le_lem_818.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_step_hyp_51718.mul ((h_step_hyp_38060.mul (dα.core_arithmetic_eq_of_matrix_zmod_lem abs_exists_lem_148 val_eq_of_prime_lem_22)).core_arithmetic_eq_lem_90 h_step_hyp_1062.1)) ((dα.core_arithmetic_eq_lem_90 pα.1).up h_step_hyp_29364.1) hu h_eq_hyp_9260
  rw [matrix_linear_eq_lem_4446 E pα hT.1, ((E.artin_galois_le_lem_818.2.2.2.1 _ r _ ((E.artin_galois_le_lem_818.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_step_hyp_1062).1).2.2.2 _ h_step_hyp_32790).2.2 _ h_eq_hyp_904,
    matrix_linear_eq_lem_4446 E h_step_hyp_1062 mk.tgt] at h_eq_hyp_1736
  refine inj_sum_prod_exists_lem h_eq_hyp_1736 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (artinGaloisDef_1328 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 PolynomialRingsNs2250).trans v2
    have matrix_linear_le_lem_1238 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_step_hyp_52766) v1
    have primeSpectrumIdealPrimeDef_4 : (1 + Z + 2) ^ IsZmodLePred10 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end OptimalSubvarieties.MatrixLinearNs1698
end
