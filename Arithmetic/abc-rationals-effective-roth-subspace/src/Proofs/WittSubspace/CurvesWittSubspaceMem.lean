import Proofs.LinearRecurrence.CurvesLinearRecurrenceEq
import Proofs.CoreArithmetic.CurvesCoeffEq896
import Proofs.WittSubspace.CurvesWittSubspaceEqPart4
import Proofs.WittSubspace.CurvesDerivCoeffEq
import Proofs.WittSubspace.CurvesLevelWeightedHomogMvpoly
import Proofs.WittSubspace.CurvesHelpersWittSubspaceEq
import Proofs.WittSubspace.CurvesDegreesWittSubspaceMem
import Proofs.WittSubspace.CurvesDegreesWittSubspace414

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_mem_lem_394 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    IsSubmoduleAbsLePred p wittPrimeDef_14 K ω x ≤ IsSubmoduleAbsLePred p wittPrimeDef_14 K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem witt_subspace_le_lem_1246 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * polynomialRingsDef_200 a N * (a * N * (N - 1)) + 3 * polynomialRingsDef_894 a N + 2 +
        (polynomialRingsDef_200 a N * (a * N * (N - 1)) + polynomialRingsDef_894 a N) ≤
      polynomialRingsDef_564 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [polynomialRingsDef_564, polynomialRingsDef_894, polynomialRingsDef_200, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem mvpoly_poly_eq_lem_1156 {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    wittMvpolyPolyDef_16 K (IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (wittSubspaceDef_144 0 0), MvPolynomial.X (wittSubspaceDef_144 2 0)] f := by
  have h : (wittMvpolyPolyDef_16 K).comp ((IsWittSubspaceLtPred K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (wittSubspaceDef_144 0 0), MvPolynomial.X (wittSubspaceDef_144 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [wittMvpolyPolyDef_16, IsWittSubspaceLtPred, wittSubspaceDef_290]
  exact DFunLike.congr_fun h f

theorem witt_subspace_le_lem_552 (h : IsWittMvpolyPolyLtPred24) : IsWittMvpolyPolyLtPred8 := by
  intro a N p _ hp G m0 ζ α β lam hG hD matrix_linear_le_lem_662 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [polynomialRingsDef_564, polynomialRingsDef_894, polynomialRingsDef_200]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set PolynomialRingsNs712 := G.map (MvPolynomial.map (wittPrimeDef_8 (p := p) (K := AlgClosureLoc6 p)))
  set Δ := Arithmetic2.D.tensor_liouville_le_lem_2 PolynomialRingsNs712 (derivative PolynomialRingsNs712)
  set ξ := wittMvpolyPolyDef_38 ζ
  have hw := weighted_homog_prop_of_mvpoly_poly_lem_6 hG
  obtain ⟨C0, val_fld_5594, hc0, hc1, h_mvpoly_poly_hyp_58⟩ := witt_mvpoly_poly_eq_lem_52 (p := p) (K := AlgClosureLoc6 p) hw
  have hL : CoreArithmeticNs3270 p (AlgClosureLoc6 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, matrix_linear_le_lem_662, val_fld_5594, hc1, h_mvpoly_poly_hyp_58⟩
  obtain ⟨b, hA⟩ := mvpoly_poly_prop_of_witt_lem hL
  have h_eq_hyp_5818 : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := witt_subspace_prop_of_coeff_lem_10 hD.val_fld_6656
      (deriv_coeff_prop_of_mvpoly_poly_lem_2 hD.val_fld_6656)
      (fun _ hi => deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hD.val_fld_6656 hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : wittMvpolyDef_42 p (AlgClosureLoc6 p) G 0 = IsWittSubspaceLtPred (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_146 PolynomialRingsNs712) := by
    rw [wittMvpolyDef_42, hc0, mvpoly_poly_eq_lem_452]
  have h_prod_ne_zero_hyp_6 : MvPolynomial.eval ξ (IsWittSubspaceLtPred (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_146 PolynomialRingsNs712)) = 0 := by
    rw [← hW]; exact mvpoly_poly_eq_zero_of_witt_lem G m0 ζ (hrel 0) 0 (by norm_num)
  have val_fld_3716 := mvpoly_poly_eq_zero_of_witt_lem G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have h_step_hyp_55418 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨h_step_hyp_51706, h_step_hyp_46626, h_weighted_homog_hyp_6, h_weighted_homog_hyp_10, matrix_linear_exists_lem_288⟩ := witt_subspace_prop_of_witt_mvpoly_lem_56 hL hw hA h_eq_hyp_5818 ξ
  obtain ⟨hat, h_ne_zero_hyp_196, hg⟩ := matrix_linear_exists_lem_288 h_prod_ne_zero_hyp_6 hx' h_step_hyp_55418
  obtain ⟨q, qs, core_arithmetic_eq_lem_856, R, R', h_step_hyp_11990, h_step_hyp_57186, coeff_ne_zero_of_val_lem⟩ := linear_recurrence_ne_zero_of_prime_lem hA h12 hat h_ne_zero_hyp_196
    (t1 := MvPolynomial.eval ξ (mvpolyPolyDef_1328 p) / ξ (0, 0) ^ (2 * p))
  have h_sum_le_hyp_90 : IsPolynomialRingsEqPred902 p a N 0 R R' :=
    ⟨h_step_hyp_57186.1.mono (by omega), h_step_hyp_57186.2.mono (by omega)⟩
  obtain ⟨q', h_step_hyp_59804, h_step_hyp_35726, h_step_hyp_49702, hq', h_step_hyp_17128, h_step_hyp_50052⟩ := core_arithmetic_prop_of_prime_lem_66 hA h12 h_step_hyp_11990 h_sum_le_hyp_90
  obtain ⟨h_step_hyp_16638, h_step_hyp_63258, h_step_hyp_33744⟩ :=
    h p (AlgClosureLoc6 p) a N G C0 b hL h12 hA q' h_step_hyp_59804 h_step_hyp_35726 R R' h_step_hyp_49702 h_step_hyp_57186 hq' h_step_hyp_17128 h_step_hyp_50052
  have h_step_hyp_48448 := h_step_hyp_33744 ξ h_prod_ne_zero_hyp_6 val_fld_3716 hx' h_step_hyp_55418 coeff_ne_zero_of_val_lem
  have hg0 : wittMvpolyPolyDef_28 p (AlgClosureLoc6 p) (IsWittSubspaceLtPred (AlgClosureLoc6 p) (mvpolyPolyMvpolyDef_146 PolynomialRingsNs712)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, PolynomialRingsNs1206, CoreArithmeticNs3744, h_step_hyp_40060, h_step_hyp_61922, h_eq_hyp_7744, h_eq_hyp_822, h_step_hyp_8368, h_step_hyp_55658⟩ :=
    witt_subspace_prop_of_mvpoly_poly_lem_364 ha (by omega) hg0 h_step_hyp_51706 h_step_hyp_46626 h_weighted_homog_hyp_6 h_weighted_homog_hyp_10 h_step_hyp_16638 h_eq_hyp_5818 h_step_hyp_63258
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_eq_hyp_6742 := witt_subspace_mem_of_weighted_homog_prime_lem_4 ha h_step_hyp_40060
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at h_eq_hyp_6742
  have h_eq_hyp_4600 : ∀ (e : ℕ) (E : wittMvpolyDef_18 (AlgClosureLoc6 p)), E.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) e →
      e ≤ p * (polynomialRingsDef_200 a N * (a * N * (N - 1)) + polynomialRingsDef_894 a N) →
      wittMvpolyPolyDef_16 (AlgClosureLoc6 p) E ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) 1
        ((polynomialRingsDef_200 a N * (a * N * (N - 1)) + polynomialRingsDef_894 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_of_weighted_homog_prime_lem_4 ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (wittMvpolyPolyDef_16 (AlgClosureLoc6 p)) h_eq_hyp_7744
  simp only [map_mul, map_pow, map_add] at heq
  rw [mvpoly_poly_eq_lem_1156, ← hW, coeff_eq_of_witt_mvpoly_lem_28 G m0,
    coeff_eq_of_witt_mvpoly_lem_28 G m0, pow_mul (wittMvpolyPolyDef_16 (AlgClosureLoc6 p) (MvPolynomial.X (0, 0))),
    ← mvpoly_poly_eq_of_prime_lem_18] at heq
  have h_step_hyp_55708 := witt_subspace_prop_of_witt_mvpoly_lem_14 hm (mvpoly_poly_eq_of_witt_lem_6 G m0) h_eq_hyp_5818 matrix_linear_le_lem_662
    h_eq_hyp_6742.2 (h_eq_hyp_4600 _ A h_eq_hyp_822 (Nat.sub_le _ _)) (h_eq_hyp_4600 _ PolynomialRingsNs1206 h_step_hyp_8368 (Nat.sub_le _ _))
    (h_eq_hyp_4600 _ CoreArithmeticNs3744 h_step_hyp_55658 (Nat.sub_le _ _)) heq (k := polynomialRingsDef_564 a N)
    (by unfold polynomialRingsDef_564; omega) (witt_subspace_le_lem_1246 ha hN)
  refine ⟨wittMvpolyPolyDef_16 (AlgClosureLoc6 p) P, witt_subspace_mem_lem_394 ?_ h_eq_hyp_6742.2, h_eq_hyp_6742.1, h_step_hyp_55708, ?_⟩
  · exact_mod_cast (by unfold polynomialRingsDef_564; omega : polynomialRingsDef_894 a N ≤ _)
  · rw [mvpoly_poly_eq_of_witt_lem_4, h_step_hyp_61922 _ h_prod_ne_zero_hyp_6]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_hyp_48448)

end ExplicitBounds.Curves
