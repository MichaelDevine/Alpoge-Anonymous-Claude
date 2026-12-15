import Proofs.PolynomialRings.PolynomialRingsNs32PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart35
import Proofs.PolynomialRings.CoreArithmeticNs6PolynomialRings530
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsCard
import Proofs.CoreArithmetic.MatrixLinearNs1664CardLe608

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32 Arithmetic2.AllDegreesForm.CoreArithmeticNs6 WittSubspaceNs70

private theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem tot_deg_le_of_mvpoly_poly_lem_354 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem polynomial_rings_eq_lem_3838 {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a) (hM : IsCardLePred94 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    IsPolynomialRingsPropPred16 (fun F _ _ ι κ _ _ => IsMvpolyPolyLogExistsPred4 F ι κ) e₀ n a (polynomialRingsDef_60 n B a) := by
  intro F _ _ ι κ _ _ s k J h_le_hyp_6602 h_step_hyp_23748 hsa hak matrix_eq_zero_lem_168 pl w g τ γ M hτ matrix_linear_eq_lem_8968 prop_fld_1538 h_matrix_hyp_10
  letI := MatrixLinearNs1664.coreArithmeticDef_1328 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : ConvexMeasureConeNs24 ι κ Unit n s k := MatrixLinearNs1664.core_arithmetic_prop_of_card_lem_20 h_le_hyp_6602 h_step_hyp_23748 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (PolynomialRingsNs1992.abelianHeightsDef_770 (Fintype.card ι) n (polynomialRingsDef_390 k s)) (mvpolyPolyDef_666 (Fintype.card ι) n (polynomialRingsDef_390 k s)))
  have card : Fintype.card (CombinatoricsGraphNs618 ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_le_hyp_6602]
  have hι := h_le_hyp_6602.trans hak
  have hκ := h_step_hyp_23748.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using schemes_curves_mem_lem_272
  obtain ⟨hk, hwf⟩ := polynomial_rings_eq_lem_6884 ι κ Unit n s k hι hκ hU hn hnk hL
  have h_le_hyp_12350 : 1 ≤ PolynomialRingsNs10.sz k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_le_hyp_2628 : ((polynomialRingsDef_60 n B a k : ℕ) : ℝ) ≤ J := le_trans ((polynomial_rings_le_of_finrank_log_lem e₀ F).2.2.1 _) matrix_eq_zero_lem_168
  have h_lt_hyp_600 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < polynomialRingsDef_60 n B a k from Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350)) h_le_hyp_2628
  obtain ⟨x, hA, hG, -⟩ := combinatorics_graph_le_lem_950 ι Unit s k hι hU schemes_curves_mem_lem_272 hs (fun j _ => g j) τ γ (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(matrix_linear_eq_lem_8968 j hj).1, div_nonneg (log_ne_zero_lem_22 _) h_lt_hyp_600.le, by rw [div_le_iff₀ h_lt_hyp_600]; linarith [(matrix_linear_eq_lem_8968 j hj).2.2.1]⟩,
      (matrix_linear_eq_lem_8968 j hj).2.2.2.1, by simpa using (matrix_linear_eq_lem_8968 j hj).2.2.2.2⟩)
  have h_eq_hyp_8844 : B (5 * a ^ 2) (PolynomialRingsNs10.sz k) ≤ polynomialRingsDef_60 n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350)
  have h_lt_hyp_1466 : artinGaloisDef_40 e₀ (B (5 * a ^ 2) (polynomialRingsDef_1060 ι κ Unit n s k x).k) F ≤ J := le_trans ((polynomial_rings_le_of_finrank_log_lem e₀ F).2.1 _ _ h_eq_hyp_8844) matrix_eq_zero_lem_168
  have hM' : logNorm M ≤ ((polynomialRingsDef_1060 ι κ Unit n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  obtain ⟨q, hq, h_le_hyp_12064, core_arithmetic_eq_lem_7230⟩ := hM F _ J (hwf x) (core_arithmetic_eq_lem_8072 ι κ n s k x) (core_arithmetic_le_lem_530 ι κ Unit n s k x schemes_curves_mem_lem_272) rfl card h_lt_hyp_1466 M prop_fld_1538 hM'
  refine ⟨q, hq, h_le_hyp_12064, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, σ, N, hpq, h_mem_hyp_2508, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (polynomial_rings_le_lem_96 polynomial_rings_eq_lem_2854 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (PolynomialRingsNs10.sz k)) J pl w g τ γ M q y e ρ x h_le_hyp_2628 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1, (matrix_linear_eq_lem_8968 j hj).2.2.1⟩) h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, σ, hpq, h_mem_hyp_2508, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := witt_subspace_ne_zero_lem_260 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact matrix_linear_eq_lem_11556 finrank_le_lem_128 matrix_linear_mem_lem_778 polynomial_rings_eq_lem_5576 abs_eq_lem_1520
    (matrix_linear_le_lem_1586 polynomial_rings_eq_lem_5576 matrix_linear_lt_lem_460 mvpoly_poly_tot_deg_le_lem_58 matrix_linear_le_lem_1830 witt_subspace_exists_lem_94 matrix_linear_exists_lem_408) matrix_linear_eq_lem_8052 ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(tot_deg_le_of_mvpoly_poly_lem_354 σ (ρ c)).trans (hρ c).1.1, witt_subspace_prop_of_mvpoly_poly_lem_138 c⟩) hkp h_le_hyp_13218 prop_fld_854
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [h_step_hyp_18680 i i.2]) hG (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
