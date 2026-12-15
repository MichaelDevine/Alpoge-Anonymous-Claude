import Proofs.LinearRecurrence.BAbsLe1792
import Proofs.MatrixLinear.MatrixLinearNs1606ArtinGaloisNs42
import Proofs.ArtinGalois.MatrixLinearNs1606ClosedEq28

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450 PureShimura.MatrixLinearNs806.MatrixLinearNs160
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 CoreArithmeticNs40)
open MatrixLinearNs826.ArtinGaloisNs2478 (det_card_iff_lem)
variable {D : PolynomialRingsNs280}
theorem artin_galois_exists_lem_810 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (sz : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) (mvpolyPolyDef_720 : PureShimuraBounds.PolynomialRingsNs78.IsDetExistsPred2 S D D.n submoduleAbsDef_18) (c : CoreArithmeticNs3740.ArtinGaloisNs72 D) :
    ∃ w r z, ∃ Δ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, CoreArithmeticNs40 D 3 w (r := r) z Δ := by
  have := PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 sz
  obtain ⟨_, _, _, _, h⟩ := mvpolyPolyDef_720
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) 3 c.cut.matrix_linear_eq_lem_14106.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) matrix_eq_lem_870).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, e⟩
theorem artin_galois_eq_lem_5566 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (submoduleDef_184 : IsComplexAnalyticExistsPred34) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticEqPred860 S := by
  intro fr D submoduleAbsDef_18 cr mvpoly_poly_tot_deg_le_lem_236 mvpolyPolyDef_720
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have := mvpoly_poly_tot_deg_le_lem_236.sz.1
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := artin_galois_exists_lem_810 abs_lt_lem_418 mvpoly_poly_tot_deg_le_lem_236.sz mvpolyPolyDef_720 cr
  obtain ⟨c, PP, re, -, artin_galois_le_lem_820, -⟩ := PureShimuraBounds.PolynomialRingsNs78.B.zmodZmodDef mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨c1, _, suppCoeffSumDef_2⟩ := mvpoly_poly_tot_deg_le_lem_236.abs_exists_lem_410
  obtain ⟨c2, _, el⟩ := mvpoly_poly_tot_deg_le_lem_236.linear_recurrence_eq_lem_798
  obtain ⟨matrix_linear_eq_lem_12938, _, fx⟩ : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_1648 D.n 1 c := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds.PolynomialRingsNs78.B.abs_le_lem_1792 abs_lt_lem_418 mvpoly_poly_tot_deg_le_lem_236.sz
  obtain ⟨Y, hY, polynomial_rings_eq_lem_6492⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (submoduleAbsDef_18 * T ^ 2 + D.n + 2) ^ c1) ∧ ArtinGaloisNs42 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow⟩
  have : Y 2 ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := by rw [hY]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  obtain ⟨e, convexMeasureDef_642, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_exists_lem_324 (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ matrix_linear_eq_lem_12938)
    (by repeat' first | exact polynomial_rings_eq_lem_6492 | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  refine ⟨e, convexMeasureDef_642.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y U B M o de artin_galois_iff_lem_86 M0 LinearRecurrenceNs110 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  refine matrix_linear_prop_lem_248 cn polynomialRingsDef_692 lv complex_analytic_eq_lem_634 hγ (core_arithmetic_le_lem_6338 D U y o).2.2.2.1 ?_
  replace o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  replace de := WittSubspaceNs26.matrix_linear_eq_lem_7278 g de
  replace artin_galois_iff_lem_86 : PureShimura.E.IsMatrixLinearExistsPred124 D (U.map (submoduleDef_162 γ).mulVecLin) := artin_galois_iff_lem_86.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : artinGaloisDef_1108 ℚ γ *ᵥ artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_762 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_762 g]
  generalize U.map (submoduleDef_162 γ).mulVecLin = U at o de artin_galois_iff_lem_86
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := gen core_arithmetic_le_lem_6338 o artin_galois_iff_lem_86
  obtain ⟨t, x, m, p, n, b⟩ := suppCoeffSumDef_2 U y _ _ G o (MatrixLinearNs1450.mono (artin_galois_le_lem_820 P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -, polynomial_rings_le_lem_1608⟩ := (el x m.1 t _ (mvpoly_poly_coeff_ne_zero_lem_2 p)).2 (MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 b fun i => MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := convexMeasureDef_106.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨polynomial_rings_not_lem_24, convexMeasureDef_106, artin_galois_eq_lem_1444 (fun b => (polynomial_rings_le_lem_1608 b).2) (mvpoly_poly_coeff_ne_zero_lem_2 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ polynomialRingsDef_842 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [polynomialRingsDef_842, sub_mulVec, sub_eq_zero]) (polynomial_rings_le_lem_1608 b)
  obtain ⟨l1, sqrtNormIntegralDef⟩ := absDef_2 core_arithmetic_le_lem_6338 val_fld_3436 ((val_fld_3436 D U y o).1 x m).1 p (abelian_heights_eq_lem_404 (d2 0).1) z fun b q => coreArithmeticDef_2204 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [abelianHeightsDef_396, ← l1, ← sqrtNormIntegralDef] at k
  rw [Fin.sum_univ_one] at d1
  refine core_arithmetic_le_lem_2044 (submoduleDef_184 D w r _ Δ M _ y x _ E M0 LinearRecurrenceNs110 (core_arithmetic_le_lem_6338 D U y o).2.2.2.1 ⟨m.1, matrix_linear_iff_lem_238.2 (matrix_linear_le_lem_430 le_rfl) m.2⟩
    (core_arithmetic_le_lem_2044 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450 PureShimura.MatrixLinearNs806.MatrixLinearNs160 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 count_2)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : PolynomialRingsNs280}
theorem card_le_lem_148 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (_ : D.n ≤ submoduleAbsDef_18)
    (matrix_linear_le_lem_2338 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2344 D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ submoduleAbsDef_18) (c : ℝ) : ∃ k ≤ PureShimuraBounds.A 20 submoduleAbsDef_18, ∀ P P', PureShimuraBounds.PolynomialRingsNs78.B.linearRecurrenceDef_84 D P c submoduleAbsDef_18 → PureShimuraBounds.PolynomialRingsNs78.B.linearRecurrenceDef_84 D P' c submoduleAbsDef_18 →
    PureShimuraBounds.PolynomialRingsNs78.B.cardDef_10 D P P' c Cb → PureShimuraBounds.PolynomialRingsNs78.B.cardDef_10 D P' P' c Cb → ∀ y U (B : ℕ), D.PolynomialRingsNs6 P c y → D.CoreArithmeticNs236 U y → D.SchemesCurvesNs30 U B →
    ∃ S : Finset (IsPolynomialRingsEqPred490 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleAbsDef (D.cen U) y, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs806.MatrixLinearNs946 D (D.cen U) t x →
      |matrixLinearDef_2 D t t| ≤ B → D.PolynomialRingsNs6 P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := matrix_linear_le_lem_2338
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨k, kl, hk⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 ((2 * (C submoduleAbsDef_18 * (((C submoduleAbsDef_18 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun P P' h1 h2 h3 h4 y U B r convexMeasureDef_126 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, core_arithmetic_eq_lem_3926, -⟩ := core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1
  obtain ⟨s, v, coreArithmeticDef_584, -⟩ := h1 U y B r convexMeasureDef_126.1 d
  obtain ⟨N, nb, mvpoly_poly_tot_deg_le_lem_236⟩ := (ha (D.cen U) _ ((ha U _ s).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2).1 y core_arithmetic_eq_lem_3926
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (submoduleAbsDef_18 * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : IsPolynomialRingsEqPred490 D.n ℝ) => ∃ V t, D.ArtinGaloisNs1668 V p ∧ D.MatrixLinearNs80 V N (of fun i j => d (0, i, j)) ∧
      MatrixLinearNs806.MatrixLinearNs946 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixMatrixDef_80 (of fun i j => d (2, i, j)) *ᵥ y ∈ matrixLinearDef_666 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ ⟨V', t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
    obtain rfl := le_antisymm (computable_le_lem_16 a2 a1 fun _ => (polynomial_rings_eq_lem_4406.2 _).1) (computable_le_lem_16 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (matrix_inj_exists_lem D.mem
      (by rw [matrix_iff_lem_144, matrix_iff_lem_144, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690] : ad D.L ℚ (submoduleDef_248 t) = ad D.L ℚ (submoduleDef_248 t'))) i)
    refine matrix_linear_eq_lem_3362 val_fld_3436 mvpoly_poly_eq_lem_1986 ⟨a1.1, ((matrixLinearDef_666 V).smul_mem_iff (tensorLiouvilleDef_20 coreArithmeticDef_584).ne').1 ?_⟩ a3 polynomial_rings_eq_lem_3516
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g ((val_fld_3436 D _ y core_arithmetic_eq_lem_3926).1 x m).1).1
  obtain ⟨-, v', h_mem_hyp_598, mvpoly_poly_eq_lem_1986⟩ := h2 _ _ N r' o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g mvpoly_poly_tot_deg_le_lem_236)
  have p' := matrix_linear_eq_zero_lem_1554 g pi
  have polynomial_rings_eq_lem_4406 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (mvpolyPolySumDef_28 (mvpoly_poly_coeff_ne_zero_lem_2 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← matrix_linear_eq_lem_12614, ← matrixLinearDef_2, artin_galois_exists_lem_1000 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have polynomial_rings_eq_lem_3516 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, transpose_mul, mul_assoc, matrix_linear_eq_zero_lem_1236 g, ← mul_assoc, matrix_linear_le_lem_512 coreArithmeticDef_584 (matrix_linear_eq_zero_lem_1696 convexMeasureDef_126 m).1, ← mul_assoc]
    refine congrArg (· * _) (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_eq_lem_5012 (core_arithmetic_le_lem_6338 D _ y core_arithmetic_eq_lem_3926).2.2.2.1 m.2
      (matrix_linear_iff_lem_238.2 (matrix_linear_le_lem_430 le_rfl) (submoduleAbsDef_2 coreArithmeticDef_584 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact core_arithmetic_iff_lem_736 coreArithmeticDef_584 convexMeasureDef_126.1)
  refine CoreArithmeticNs2740 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_mem_hyp_598, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(mvpoly_poly_eq_lem_1986 i j).trans (Nat.cast_le.2 (by omega)), (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_4406 i j)).trans (Nat.cast_le.2 (by omega)),
      (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_3516 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := polynomial_rings_dvd_of_mvpoly_poly_lem convexMeasureDef_126.1 (submoduleAbsDef_2 coreArithmeticDef_584 (y - u)) fun z k => (core_arithmetic_eq_lem_192 coreArithmeticDef_584 _ k).trans (mul_eq_zero_of_right _ ((matrix_linear_eq_lem_2948 _ _).trans
      (((prod_mem_of_submodule_lem_12 D).2 y convexMeasureDef_126.1.1).2.2 U ((val_fld_3346 D U y).2 convexMeasureDef_126).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, core_arithmetic_ne_zero_lem_70 coreArithmeticDef_584 convexMeasureDef_126.1 hu] at e
    change (B : ℝ) • matrixMatrixDef_80 γ.1 *ᵥ x - matrixMatrixDef_80 (γ.1 * v) *ᵥ y ∈ _
    rw [matrix_eq_lem_2440, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact WittSubspaceNs26.matrix_linear_mem_lem_124 (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem artin_galois_prop_lem_1830 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (c1 : SchemesCurvesNs34) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (core_arithmetic_eq_lem_17194 : IsMatrixLinearEqPred1416)
    (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (abs_exists_lem_148 : PolynomialRingsNs1684) (pc : TensorLiouvilleNs122) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticEqPred242 S := by
  classical
  intro D submoduleAbsDef_18 mvpoly_poly_tot_deg_le_lem_236
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨c, PP, re, _, artin_galois_le_lem_820, Cb, IsCoreArithmeticLtPred24, bs⟩ := PureShimuraBounds.PolynomialRingsNs78.B.zmodZmodDef mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨K, _, matrix_linear_le_lem_2088⟩ := card_le_lem_148 abs_lt_lem_418 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 prod_mem_of_submodule_lem_12 mvpoly_poly_tot_deg_le_lem_236.sz.1 mvpoly_poly_tot_deg_le_lem_236.matrix_linear_le_lem_2338 IsCoreArithmeticLtPred24 c
  obtain ⟨e, el, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5628 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y k₀ U t x B hk convexMeasureDef_126 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_hyp_53974 := (complex_analytic_eq_lem_634 D D _ U y ((lv D 3).2 γ g) convexMeasureDef_126.1).2.2.2.2 convexMeasureDef_126
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at h_step_hyp_53974
  choose! Q IsZmodLePred10 hQ using fun P' (h' : P' ∈ PP) => matrix_linear_le_lem_2088 P P' (artin_galois_le_lem_820 P hP) (artin_galois_le_lem_820 P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr h_step_hyp_53974 (WittSubspaceNs26.matrix_linear_eq_lem_7278 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (matrix_linear_lt_lem_352 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, IsMvpolyPolyLtPred22, IsNormLePred22, -⟩ := artin_galois_exists_lem_742 core_arithmetic_le_lem_6338 val_fld_3346 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194 m convexMeasureDef_126 h
    obtain ⟨t', p, q⟩ := artin_galois_exists_lem_850 m0 abs_exists_lem_148 pc matrix_linear_eq_lem_1488 mv (k D v' v IsMvpolyPolyLtPred22.symm U U IsNormLePred22).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (polynomial_rings_eq_of_mvpoly_poly_lem_762 g ▸ (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (polynomial_rings_eq_of_mvpoly_poly_lem_762 g ▸ matrix_linear_eq_zero_lem_1554 g p) (by rwa [artin_galois_exists_lem_1000 g, q]) r⟩, _, WittSubspaceNs26.core_arithmetic_eq_lem_24950 β γ x' ▸
        ((m0 D (matrixLinearDef_1564 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (IsZmodLePred10 P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => core_arithmetic_eq_lem_2488 lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 complex_analytic_eq_lem_634 c2 m0 c1 matrix_linear_le_lem_368 core_arithmetic_eq_lem_17194 m m' convexMeasureDef_126 h⟩
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
