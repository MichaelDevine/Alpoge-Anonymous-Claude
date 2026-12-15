import Proofs.MatrixLinear.PolynomialRingsNs1018MatrixLinearIff
import Proofs.MatrixLinear.PolynomialRingsNs1018ArithMatrixLinearLe
import Proofs.CombinatoricsGraph.PolynomialRingsNs1018CombinatoricsGraphLe
import Proofs.MatrixLinear.PolynomialRingsNs1018ListsMatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs1018ChainMatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsEq
import Proofs.MatrixLinear.PolynomialRingsNs1018MatrixLinear98
import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsLe
import Proofs.CoreArithmetic.PolynomialRingsNs1018CoreArithmeticLe
import Proofs.MatrixLinear.ConstantTupleLinFinrankEqSubmodule
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLePart2
import Proofs.PolynomialRings.ConstantTuplePolynomialRingsLePart2
import Proofs.PolynomialRings.ConstantTupleLogExpAbs
import Proofs.MatrixLinear.ConstantTupleMatrixLinear1070
import Proofs.PolynomialRings.WittSubspaceNs908SumProdEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville MvPolynomial Arithmetic2.E Arithmetic2.E.WittSubspaceNs908

theorem polynomial_rings_prop_of_card_lem_38 [PolynomialRingsNs10] (span : ArtinGaloisNs674) {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : ConvexMeasureConeNs24 ι κ φ n s k)
    (hF : ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126 → (∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1) →
      IsPrimeExistsPred126 (polynomialRingsDef_1060 ι κ φ n s k x) Q Q) :
    IsPrimeCoprimeSumExistsPred ι κ φ n s k ((Q + 1) * PolynomialRingsNs10.sz k) ((Q + 1) * PolynomialRingsNs10.sz k) := by
  intro J pl w g τ γ M matrix_eq_zero_lem_168 hτ matrix_linear_eq_lem_8968 hM h_matrix_hyp_10
  have hs := hL.le
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := polynomial_rings_eq_lem_6884 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_le_hyp_12350 : 1 ≤ PolynomialRingsNs10.sz k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_lt_hyp_600 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350) matrix_eq_zero_lem_168
  obtain ⟨x, hA, hG, -⟩ := combinatorics_graph_le_lem_950 ι φ s k hι hφ schemes_curves_mem_lem_272 hs g τ γ (fun j f => artinGaloisDef (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((matrix_linear_eq_lem_8968 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le, by
      rw [div_le_iff₀ h_lt_hyp_600]; linarith [((matrix_linear_eq_lem_8968 j hj).1 f).2.2.2]⟩, (matrix_linear_eq_lem_8968 j hj).2.2.1, (matrix_linear_eq_lem_8968 j hj).2.2.2⟩)
  have hM' : artinGaloisDef M ≤ ((polynomialRingsDef_1060 ι κ φ n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  have h_lt_hyp_1466 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    exact_mod_cast (show Q ≤ (Q + 1) * PolynomialRingsNs10.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350))
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hF x (hwf x) (core_arithmetic_le_lem_530 ι κ φ n s k x schemes_curves_mem_lem_272) J h_lt_hyp_1466 M hM hM'
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, N, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (polynomial_rings_le_lem_1736 polynomial_rings_eq_lem_1044 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1⟩) h_dvd_hyp_212 h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, h_step_hyp_3920, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_le_lem_26⟩ := abs_eq_lem_656 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_hyp_18680 hz
  exact matrix_linear_eq_lem_1130 coreArithmeticDef_42 matrix_linear_mem_lem_730 polynomial_rings_eq_lem_488 span (matrix_linear_le_lem_2330 polynomial_rings_eq_lem_488 matrix_linear_lt_lem_460 mvpoly_poly_supp_subset_lem_2 matrix_linear_eq_lem_7042 matrix_linear_eq_lem_11390 witt_subspace_exists_lem_120) matrix_linear_le_lem_1420 ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (artinGaloisDef_864 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => artinGaloisDef (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => artinGaloisDef (w i f) / J)
    (fun c => ⟨(hρ c).1.1, log_height_le_lem_26 c⟩) (fun j _ f => by rw [totalDegree_X]; exact schemes_curves_mem_lem_272) hkp h_le_hyp_13218 prop_fld_854
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
