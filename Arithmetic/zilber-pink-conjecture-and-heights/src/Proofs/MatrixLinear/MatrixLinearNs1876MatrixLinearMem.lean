import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixLinearEq
import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.MatrixLinearNs1676.MatrixLinearNs2118 ArtinGaloisNs2270
open W (IsMultiplicativeSpectrumPoint coreArithmeticDef_224 IsMatrixMatrixExistsPred24)

variable {D : PolynomialRingsNs280}

theorem matrix_linear_mem_lem_2064 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  matrix_eq_lem_1854 γ y ▸ (core_arithmetic_eq_of_matrix_lem_184 h).2.2.2 y m
theorem matrix_linear_eq_lem_3608 {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) {U : MatrixLinearNs1520 D.n} (h : D.deriv_sum_eq_of_coeff_lem U = ⊥) :
    D.deriv_sum_eq_of_coeff_lem (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : MatrixLinearNs1520 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem matrix_linear_eq_lem_3414 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {x : IsPolynomialRingsEqPred490 D.n ℝ} (c : D.CombinatoricsGraphNs366 x) : D.CombinatoricsGraphNs366 (arithmeticAction γ x) := by
  have a := core_arithmetic_eq_of_matrix_lem_184 h
  obtain ⟨-, -, -, m, -⟩ := matrix_linear_eq_lem_10740 D D (matrixMatrixDef_106 γ) _ x a (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 c.1))
  refine ⟨matrix_linear_mem_lem_2064 h c.1, ?_⟩
  rw [← matrix_eq_lem_1854]
  change D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ x)) = ⊥
  rw [m]
  exact matrix_linear_eq_lem_3608 a c.2
theorem matrix_linear_eq_zero_lem_840 {y : IsPolynomialRingsEqPred490 D.n ℝ} (c : D.CombinatoricsGraphNs366 y) {U : MatrixLinearNs1520 D.n} (a : D.ConvexMeasureNs1540 U y)
    (hU : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.submoduleDef_14 y) : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' = 0 := by
  have le : D.submoduleDef_14 y ≤ U := sInf_le ⟨a.2.1, a.2.2⟩
  have prodDef_40 : y ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := (matrix_linear_eq_lem_13516 c.1).2.2
  have matrixLinearDef_184 : ∀ b ∈ D.submoduleDef_14 y, ∀ b' ∈ D.submoduleDef_14 y, ad D.L ℚ b *ᵥ b' = 0 := fun b m b' m' =>
    (Submodule.mem_bot ℚ).1 (c.2 ▸ Submodule.subset_span ⟨b, m, b', m', rfl⟩)
  have z : ∀ b ∈ D.submoduleDef_14 y, b ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 → b = 0 := fun b m e =>
    PureShimura.MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_eq_zero_lem_92 (PureShimura.MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_eq_zero_lem_1284 c.1 (submodule_iff_lem_168 c.2 y prodDef_40 _ (submodule_iff_lem_144 m)) (by
      rw [PureShimura.MatrixLinearNs806.matrixLinearDef_2, WittSubspaceNs26.matrix_linear_mem_lem_958, e, Rat.cast_zero]))
  have s1 : ∀ b ∈ D.submoduleDef_14 y, ∀ x ∈ U, ad D.L ℚ b *ᵥ x = 0 := fun b m x hx => by
    have coreArithmeticDef_2492 := hU b (le m) x hx
    refine z _ coreArithmeticDef_2492 ?_
    rw [matrix_eq_lem_1636, matrixLinearDef_184 b m _ coreArithmeticDef_2492, mulVec_zero, dotProduct_zero, neg_zero]
  intro x hx x' hx'
  have matrix_eq_lem_2602 := hU x hx x' hx'
  refine z _ matrix_eq_lem_2602 ?_
  rw [matrix_eq_lem_1636, matrix_eq_lem_1910, s1 _ matrix_eq_lem_2602 x hx, neg_zero, mulVec_zero, dotProduct_zero, neg_zero]
theorem matrix_linear_prop_lem_2152 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (s : ArtinGaloisNs818 D R) (sp : IsMultiplicativeSpectrumPoint D R y) {α : CoreArithmeticNs1920 D.n ℚ}
    (a : D.MatrixLinearNs62 D α) (q : MatrixLinearNs1734 R α) (q' : MatrixLinearNs1734 R α⁻¹) : IsMultiplicativeSpectrumPoint D (IsCombinatoricsGraphLePred60 F R) (coreArithmeticDef_224 α y) := by
  have deriv_norm_integral_le_lem_2 : ∀ β : CoreArithmeticNs1920 D.n ℚ, MatrixLinearNs1734 R β → IsMatrixMatrixExistsPred24 R.factorial β := fun β h =>
    ⟨R.factorial, Nat.factorial_pos R, le_rfl, fun i j => Nat.dvd_factorial (β i j).den_pos (poly_coeff_nat_deg_eq_lem (h i j)).1⟩
  refine MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 (MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_prop_lem_1582 a (deriv_norm_integral_le_lem_2 α q) (deriv_norm_integral_le_lem_2 _ q') sp) ?_
  have abs_lt_lem_418 := s.1
  have f1 : R.factorial ≤ A 1 R := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 le_rfl
  have f2 : R.factorial ^ 2 ≤ A 2 R := tensorPower abs_lt_lem_418 f1 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))
  have linear_recurrence_eq_lem_228 : R * R.factorial ^ 2 ≤ A 3 R := core_arithmetic_le_lem_90 abs_lt_lem_418 (IsIdealAbsExistsPred le_rfl) (up f2)
  have linear_recurrence_eq_lem_836 : R * R.factorial ^ 2 * R.factorial ≤ A 4 R := core_arithmetic_le_lem_90 abs_lt_lem_418 linear_recurrence_eq_lem_228 (up f1)
  have e : F R ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_4370 g (j := 0) (by decide)
  exact (up linear_recurrence_eq_lem_836 (by decide : 4 ≤ 9)).trans ((g.le R).trans e)
theorem matrix_linear_exists_lem_548 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (red : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (matrixLinearDef_1370 : MatrixLinearNs1292.CoreArithmeticNs3092 F) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) {R : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
    (s : ArtinGaloisNs818 D R) (sp : IsMultiplicativeSpectrumPoint D R y) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1402.CoreArithmeticNs782 D (IsCombinatoricsGraphLePred60 F R) (arithmeticAction γ y) := by
  obtain ⟨mvpolyPolyDef_720, matrix_linear_exists_lem_784, N, hN, U, hA, hU, den⟩ := sp
  have artinGaloisDef_632 : y ∈ D.X := mvpolyPolyDef_720.1
  have c : D.CombinatoricsGraphNs366 y := ((abs_subset_lem D).2.1 y artinGaloisDef_632).2 matrix_linear_exists_lem_784
  have matrixLinearDef_184 := matrix_linear_eq_zero_lem_840 c hA hU
  obtain ⟨γ, hγ, matrix_linear_exists_lem_470⟩ := (red D R s).1 y artinGaloisDef_632
  have artinGaloisDef_260 := polynomial_rings_eq_lem_90 hγ
  obtain ⟨h_step_hyp_40332, -, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 artinGaloisDef_260 (abelian_heights_eq_lem_404 hA)
  have den' := WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 den
  choose v core_arithmetic_eq_lem_15176 using fun i => den'.2 (Pi.single i 1)
  have pr : D.MatrixLinearNs80 (U.map (submoduleDef_162 γ).mulVecLin) N (of v)ᵀ :=
    complex_analytic_prop_lem_120 den'.1 v fun i => ⟨(core_arithmetic_eq_lem_15176 i).1, fun x m => by simpa only [complex_analytic_eq_zero_lem_32] using (core_arithmetic_eq_lem_15176 i).2 x m⟩
  have artin_galois_le_lem_820 := (red D (F R) (matrix_linear_le_lem_2262 s (abs_eq_lem_1510 g R))).2.1 _ (arithmeticAction γ y) N (of v)ᵀ matrix_linear_exists_lem_470 h_step_hyp_40332 pr
  have K1 : 1 ≤ F (F R) * R ^ 2 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) ((s.1.trans (abs_eq_lem_1510 g R)).trans (abs_eq_lem_1510 g _))))
    (pow_ne_zero 2 (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by decide) s.1))))
  have vb : ∀ i j, |(of v)ᵀ i j| ≤ ((F (F R) * R ^ 2 : ℕ) : ℤ) := fun i j => (artin_galois_le_lem_820 i j).trans (by
    push_cast; gcongr)
  have artin_galois_le_of_submodule_sum_lem : U.map (submoduleDef_162 γ).mulVecLin ≤ Submodule.span ℚ {w ∈ U.map (submoduleDef_162 γ).mulVecLin | MatrixLinearNs1292.LinearRecurrenceNs128 (F (F R) * R ^ 2) w} := by
    intro x m
    have MatrixLinearNs996 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 den.1.ne'
    refine (Submodule.smul_mem_iff _ MatrixLinearNs996).1 ?_
    have col : ∀ j, submoduleDef_248 ((of v)ᵀ *ᵥ Pi.single j 1) ∈ {w ∈ U.map (submoduleDef_162 γ).mulVecLin | MatrixLinearNs1292.LinearRecurrenceNs128 (F (F R) * R ^ 2) w} :=
      fun j => ⟨(pr.2 _).1, fun i => PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (by simpa using vb i j) K1⟩
    have e : (N : ℚ) • x = ∑ j, x j • submoduleDef_248 ((of v)ᵀ *ᵥ Pi.single j 1) := by
      refine sub_eq_zero.1 (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h_step_hyp_40332 (sub_mem (Submodule.smul_mem _ _ m)
        (sum_mem fun j _ => Submodule.smul_mem _ _ (pr.2 _).1)) fun z u => ?_)
      rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • submoduleDef_248 (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℤ) by
        simp only [complex_analytic_eq_zero_lem_32, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (pr.2 _).2 z u, smul_zero]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (col j))
  have sl : MatrixLinearNs1292.PolynomialRingsNs1906 (F (F R) * R ^ 2 + R) D.L := ⟨s.1.trans le_add_self,
    ⟨s.2.1.1.trans le_add_self, fun i k m => (s.2.1.2 i k m).trans (Nat.cast_le.2 le_add_self)⟩⟩
  have h_step_hyp_8234 : MatrixLinearNs1292.WittSubspaceNs628 (F (F R) * R ^ 2 + R) (U.map (submoduleDef_162 γ).mulVecLin) :=
    artin_galois_le_of_submodule_sum_lem.trans (Submodule.span_mono fun w h => ⟨h.1, fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h.2 i) le_self_add⟩)
  have h_step_hyp_332 : D.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) := ⟨h_step_hyp_40332.1, h_step_hyp_40332.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 hA.2.2⟩
  have hom : ∀ x, submoduleDef_162 γ * ad D.L ℚ x = ad D.L ℚ (submoduleDef_162 γ *ᵥ x) * submoduleDef_162 γ := (core_arithmetic_eq_of_matrix_lem_184 hγ).2.2.1
  have prop_fld_1056 : U.map (submoduleDef_162 γ).mulVecLin ≤ D.cen (U.map (submoduleDef_162 γ).mulVecLin) := by
    rintro _ ⟨w, hw, rfl⟩
    refine matrix_linear_iff_lem_1120.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ad D.L ℚ (submoduleDef_162 γ *ᵥ u) *ᵥ (submoduleDef_162 γ *ᵥ w) = 0
    rw [mulVec_mulVec, ← hom u, ← mulVec_mulVec, matrixLinearDef_184 u hu w hw, mulVec_zero]
  have schemesCurvesDef_666 := ((matrixLinearDef_1370 D _ (U.map (submoduleDef_162 γ).mulVecLin) (U.map (submoduleDef_162 γ).mulVecLin) sl).2.2.2 h_step_hyp_8234).2.2.2.2.1 _ h_step_hyp_332 prop_fld_1056
  have Q : ContainsSpecialLinear (F (F R)) := (s.1.trans (abs_eq_lem_1510 g R)).trans (abs_eq_lem_1510 g _)
  have abelianHeightsDef_526 : R ≤ A 0 (F (F R)) := (abs_eq_lem_1510 g R).trans (abs_eq_lem_1510 g _)
  have r2 : R ^ 2 ≤ A 1 (F (F R)) := tensorPower Q abelianHeightsDef_526 (IsAbelianHeightsLePred24 Q (by decide))
  have matrix_linear_le_lem_238 : F (F R) * R ^ 2 ≤ A 2 (F (F R)) := core_arithmetic_le_lem_90 Q (IsIdealAbsExistsPred le_rfl) (up r2)
  have matrix_linear_le_lem_1950 : F (F R) * R ^ 2 + R ≤ A 3 (F (F R)) := ad Q matrix_linear_le_lem_238 (up abelianHeightsDef_526)
  have val_fld_864 : F (F (F R) * R ^ 2 + R) ≤ F (F (F (F R))) := g.mono ((up matrix_linear_le_lem_1950 (by decide : 3 ≤ 9)).trans (g.le _))
  have prop_fld_2136 : F (F (F (F R))) ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_eq_zero_lem_8 g (i := 4) (j := 0) le_rfl
  exact ⟨γ, hγ, matrix_linear_eq_lem_3414 hγ c, fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (schemesCurvesDef_666 j.1) (val_fld_864.trans prop_fld_2136)⟩
theorem matrix_linear_eq_lem_10948 (abs_subset_lem : PureShimura.F.IsAbsMemPred16) : IsCoreArithmeticEqPred314 := fun F g red matrixLinearDef_1370 D R y s sp =>
  ⟨matrix_linear_exists_lem_548 g red matrixLinearDef_1370 abs_subset_lem s sp, fun _ a q q' => matrix_linear_prop_lem_2152 g s sp a q q'⟩
theorem matrix_linear_eq_lem_5852 : IsCoreArithmeticEqPred314 := matrix_linear_eq_lem_10948 (finrank_submodule_eq_lem_24 matrix_linear_eq_lem_10916 submodule_eq_lem_448)
end PureShimuraBounds.MatrixLinearNs1876
