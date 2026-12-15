import Proofs.WittSubspace.DRenameWeightedHomogMvpoly
import Proofs.WittSubspace.DDegreesWittSubspace56
import Proofs.WittSubspace.DMatrixLinearEq
import Proofs.WittSubspace.DRenameWittSubspaceEq
import Proofs.WittSubspace.DDegreesWittSubspaceMem
import Proofs.MatrixLinear.DWeightWeightedHomogIff

noncomputable section
namespace Arithmetic2.D
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem witt_subspace_le_lem_1018 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * MatrixLinearNs1090 a N * (a * N * (N - 1)) + 3 * polynomial_rings_ne_zero_lem_12 a N + 2 + (MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N) ≤ polynomialRingsDef_192 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [MatrixLinearNs1090, polynomial_rings_ne_zero_lem_12, polynomialRingsDef_192, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem mvpoly_poly_eq_lem_154 {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    wittMvpolyPolyDef_58 K (mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (mvpolyPolySuppDef_10 0 0), MvPolynomial.X (mvpolyPolySuppDef_10 2 0)] f := by
  have h : (wittMvpolyPolyDef_58 K).comp ((mvpolyPolyDef_518 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (mvpolyPolySuppDef_10 0 0), MvPolynomial.X (mvpolyPolySuppDef_10 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [wittMvpolyPolyDef_58, mvpolyPolyDef_518, wittSubspaceDef_716]
  exact DFunLike.congr_fun h f

theorem witt_subspace_prop_of_coeff_lem_6 (hW : IsWittMvpolyPolyLtPred10) (hP : IsMvpolyPolyWeightedHomogNeZeroPred) (hF : IsWittMvpolyPolyNeZeroPred4)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (ArtinGaloisNs1316 K)[X]), PolynomialRingsNs232 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (tensor_liouville_le_lem_2 G H).IsHomogeneous (N * w)) : IsWittSubspaceEqPred648 := by
  intro h0 _ _ _ _ _ h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_52850 h_step_hyp_13094 h_step_hyp_47008 a N p _ hp G m0 ζ α β lam hG hD matrix_linear_le_lem_662 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold polynomialRingsDef_192 polynomial_rings_ne_zero_lem_12 MatrixLinearNs1090
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, log_height_abs_le_lem, h_eq_hyp_2418, h_prime_hyp_2, matrix_linear_eq_of_mvpoly_poly_lem_12, witt_subspace_eq_zero_lem_174, IsPolyCoeffNatDegLePred6, h_step_hyp_40868⟩ := hW p (AlgClosureLoc6 p) a N G m0 ζ hG
  obtain ⟨C0, val_fld_5594, hc0, hc1, h_mvpoly_poly_hyp_58⟩ := h7 p (AlgClosureLoc6 p) a (a * N) (mvpolyPolyMvpolyDef_416 G) hhom
  have h_step_hyp_58680 : Lift p (AlgClosureLoc6 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, matrix_linear_le_lem_662, val_fld_5594, hc1, h_mvpoly_poly_hyp_58⟩
  obtain ⟨b, h_step_hyp_49488⟩ := h_dvd_hyp_98 p (AlgClosureLoc6 p) a N G C0 h_step_hyp_58680
  have h_eq_hyp_5818 : (tensor_liouville_le_lem_2 (G.map (MvPolynomial.map wittPrimeDef_28)) (derivative (G.map (MvPolynomial.map wittPrimeDef_28)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (AlgClosureLoc6 p) a N (a * (N - 1)) _ _ hD.form (deriv_coeff_prop_lem hD.form)
      (deriv_coeff_eq_zero_lem_22 hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have h_prod_ne_zero_hyp_6 : MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (mvpolyPolyDef_518 (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map wittPrimeDef_28)))) = 0 := by
    have h := witt_subspace_eq_zero_lem_174 (hrel 0) 0 (by norm_num)
    unfold wittMvpolyDef_14 at h
    rwa [hc0, log_height_abs_le_lem] at h
  have val_fld_3716 := witt_subspace_eq_zero_lem_174 (hrel 0) 1 (by norm_num)
  have hx' : wittMvpolyPolyDef_18 ζ (0, 0) ≠ 0 := hx
  have h_step_hyp_55418 : MvPolynomial.eval ![wittMvpolyPolyDef_18 ζ (0, 0), wittMvpolyPolyDef_18 ζ (2, 0)]
      (tensor_liouville_le_lem_2 (G.map (MvPolynomial.map wittPrimeDef_28)) (derivative (G.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 := hΔ
  obtain ⟨h_step_hyp_51706, h_step_hyp_46626, h_weighted_homog_hyp_6, h_weighted_homog_hyp_10, matrix_linear_exists_lem_288⟩ := witt_subspace_eq_lem_3194 p (AlgClosureLoc6 p) a N G C0 b (wittMvpolyPolyDef_18 ζ) h_step_hyp_58680 hhom h_step_hyp_49488 h_eq_hyp_5818
  obtain ⟨hat, h_ne_zero_hyp_196, hg⟩ := matrix_linear_exists_lem_288 h_prod_ne_zero_hyp_6 hx' h_step_hyp_55418
  obtain ⟨q, qs, core_arithmetic_eq_lem_856, R, R', h_step_hyp_11990, h_step_hyp_57186, coeff_ne_zero_of_val_lem⟩ := h5 (AlgClosureLoc6 p) p a N _ b _ _ h_step_hyp_49488 h12 _ _
    (MvPolynomial.eval (wittMvpolyPolyDef_18 ζ) (PolynomialRingsNs120 p) / wittMvpolyPolyDef_18 ζ (0, 0) ^ (2 * p)) hat h_ne_zero_hyp_196
  have h_sum_le_hyp_90 : CoreArithmeticNs3798 p a N 0 R R' :=
    ⟨(h0 (AlgClosureLoc6 p) a).2.2.1 _ _ _ (by omega) h_step_hyp_57186.1, (h0 (AlgClosureLoc6 p) a).2.2.1 _ _ _ (by omega) h_step_hyp_57186.2⟩
  obtain ⟨q', h_step_hyp_59804, h_step_hyp_35726, h_step_hyp_49702, hq', h_step_hyp_17128, h_step_hyp_50052⟩ := core_arithmetic_eq_lem_23628 (AlgClosureLoc6 p) p a N _ b _ _ h_step_hyp_49488 h12 q qs core_arithmetic_eq_lem_856 R R' h_step_hyp_11990 h_sum_le_hyp_90
  obtain ⟨h_step_hyp_16638, h_step_hyp_63258, h_step_hyp_33744⟩ := h_eq_hyp_32 p (AlgClosureLoc6 p) a N G C0 b h_step_hyp_58680 h12 h_step_hyp_49488 q' h_step_hyp_59804 h_step_hyp_35726 R R' h_step_hyp_49702 h_step_hyp_57186 hq' h_step_hyp_17128 h_step_hyp_50052
  have h_step_hyp_48448 := h_step_hyp_33744 (wittMvpolyPolyDef_18 ζ) h_prod_ne_zero_hyp_6 val_fld_3716 hx' h_step_hyp_55418 coeff_ne_zero_of_val_lem
  have hg0 : mvpolyPolyDerivDef_46 p (AlgClosureLoc6 p) (mvpolyPolyDef_518 (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, PolynomialRingsNs1206, CoreArithmeticNs3744, h_step_hyp_40060, h_step_hyp_61922, h_eq_hyp_7744, hA, h_step_hyp_4904, val_fld_2826⟩ := hP p (AlgClosureLoc6 p) a N (a * N * (N - 1)) _ (wittMvpolyDef_14 p (AlgClosureLoc6 p) G 1)
    (ComplexAnalyticNs62 p a N q' h_step_hyp_59804 h_step_hyp_35726) _ h_step_hyp_48100 h_step_hyp_52850 h_step_hyp_13094 ha (by omega) hg0 h_step_hyp_51706 h_step_hyp_46626 h_weighted_homog_hyp_6 h_weighted_homog_hyp_10 h_step_hyp_16638 h_eq_hyp_5818 h_step_hyp_63258
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_eq_hyp_6742 := IsPolyCoeffNatDegLePred6 ha _ P h_step_hyp_40060
  have core_arithmetic_le_lem_1142 : ((p * polynomial_rings_ne_zero_lem_12 a N : ℕ) : ℝ) / p = polynomial_rings_ne_zero_lem_12 a N := by
    push_cast; field_simp
  rw [core_arithmetic_le_lem_1142] at h_eq_hyp_6742
  have h_eq_hyp_4600 : ∀ (e : ℕ) (E : CoreArithmeticNs626 (AlgClosureLoc6 p)), E.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) e →
      e ≤ p * (MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N) →
      wittMvpolyPolyDef_58 (AlgClosureLoc6 p) E ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 ((MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine matrix_linear_mem_lem_974 (IsPolyCoeffNatDegLePred6 ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have h_step_hyp_32018 : wittMvpolyPolyDef_58 (AlgClosureLoc6 p) (mvpolyPolyDef_518 (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map wittPrimeDef_28)))) =
      (wittWittMvpolyDef_8 p (AlgClosureLoc6 p) G m0 0).coeff 0 := by
    rw [← h_eq_hyp_2418 0 (by norm_num)]
    unfold wittMvpolyDef_14
    rw [hc0, log_height_abs_le_lem]
  have heq := congrArg (wittMvpolyPolyDef_58 (AlgClosureLoc6 p)) h_eq_hyp_7744
  simp only [map_mul, map_pow, map_add] at heq
  rw [mvpoly_poly_eq_lem_154, h_step_hyp_32018, h_eq_hyp_2418 1 (by norm_num), pow_mul (wittMvpolyPolyDef_58 (AlgClosureLoc6 p) (MvPolynomial.X (0, 0))), ← h_step_hyp_40868] at heq
  have h_step_hyp_55708 := hF p (AlgClosureLoc6 p) (wittWittMvpolyDef_8 p (AlgClosureLoc6 p) G m0) (wittPrimeDef_28 m0) _ (wittMvpolyPolyDef_58 _ P) (wittMvpolyPolyDef_58 _ A) (wittMvpolyPolyDef_58 _ PolynomialRingsNs1206) (wittMvpolyPolyDef_58 _ CoreArithmeticNs3744)
    (a * N * (N - 1)) (MatrixLinearNs1090 a N) (polynomial_rings_ne_zero_lem_12 a N) (MatrixLinearNs1090 a N * (a * N * (N - 1)) + polynomial_rings_ne_zero_lem_12 a N) (polynomialRingsDef_192 a N) h_step_hyp_47008 hm h_prime_hyp_2 h_eq_hyp_5818 matrix_linear_le_lem_662
    h_eq_hyp_6742.2 (h_eq_hyp_4600 _ A hA (Nat.sub_le _ _)) (h_eq_hyp_4600 _ PolynomialRingsNs1206 h_step_hyp_4904 (Nat.sub_le _ _)) (h_eq_hyp_4600 _ CoreArithmeticNs3744 val_fld_2826 (Nat.sub_le _ _)) heq
    (by unfold polynomialRingsDef_192; omega) (witt_subspace_le_lem_1018 ha hN)
  refine ⟨wittMvpolyPolyDef_58 _ P, matrix_linear_mem_lem_974 h_eq_hyp_6742.2 (by exact_mod_cast (by unfold polynomialRingsDef_192; omega : polynomial_rings_ne_zero_lem_12 a N ≤ polynomialRingsDef_192 a N)), h_eq_hyp_6742.1,
    h_step_hyp_55708, ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_61922 _ h_prod_ne_zero_hyp_6]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_hyp_48448)

theorem witt_subspace_eq_lem_1954 : IsWittSubspaceEqPred648 :=
  witt_subspace_prop_of_coeff_lem_6 witt_subspace_ne_zero_lem_38 witt_subspace_eq_lem_3562 witt_subspace_eq_lem_942 fun _ _ _ _ _ _ _ hG hH h_lt_hyp_1960 => matrix_linear_prop_of_coeff_lem_6 hG hH h_lt_hyp_1960

end Arithmetic2.D
