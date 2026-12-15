import Proofs.PolynomialRings.PolynomialRingsNs32MatrixLinearLists
import Proofs.WittSubspace.PolynomialRingsNs32PolynomialRingsStruct136
import Proofs.PolynomialRings.WittSubspaceNs908AbsMvpolyPoly

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open WittSubspaceNs70

private theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem tot_deg_le_of_mvpoly_poly_lem_354 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem polynomial_rings_prop_lem_1298 (hT : FinrankLogStruct6) (h1 : MatrixLinearLinNs2) (h_step_hyp_19634 : MatrixLinearNs2278) (h1f : PolynomialRingsNs1518) (h2 : WittSubspaceNs738)
    (h_step_hyp_14544 : CardStruct128) (h_step_hyp_35854 : CardSumStruct16) (h_eq_hyp_32 : MvpolyPolyPrimeStruct16) (h_step_hyp_48100 : MatrixLinearListsNs) (h_step_hyp_9214 : MatrixLinearNs2186) (h_step_hyp_13094 : IsLogLePred80)
    (hτ1 : E.WittSubspaceNs908.PolynomialRingsStruct70) (complex_analytic_eq_lem_858 : PolynomialRingsStruct136) (polynomial_rings_eq_lem_5442 : PolynomialRingsNs1564) (hV : PolynomialRingsNs690) (hR : WittSubspaceNs598) :
    IsWittSubspaceEqPred942 := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs matrix_eq_zero_lem_168 pl w g τ γ M hτ matrix_linear_eq_lem_8968 prop_fld_1538 h_matrix_hyp_10
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using schemes_curves_mem_lem_272
  obtain ⟨hk, hwf⟩ := h_step_hyp_14544 ι κ Unit n s k hι hκ hU hn hnk hs
  have h_le_hyp_12350 : 1 ≤ constantSizeC k := le_trans schemes_curves_mem_lem_272 hk.le
  have h_le_hyp_2628 : ((E.constantC B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) matrix_eq_zero_lem_168
  have h_lt_hyp_600 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.constantC B k from Nat.mul_pos (Nat.succ_pos _) h_le_hyp_12350)) h_le_hyp_2628
  obtain ⟨x, hA, hG, -⟩ := h_step_hyp_35854 ι Unit s k hι hU schemes_curves_mem_lem_272 hs (fun j _ => g j) τ γ (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(matrix_linear_eq_lem_8968 j hj).1, div_nonneg (log_ne_zero_lem_22 _) h_lt_hyp_600.le, by rw [div_le_iff₀ h_lt_hyp_600]; linarith [(matrix_linear_eq_lem_8968 j hj).2.2.1]⟩,
      (matrix_linear_eq_lem_8968 j hj).2.2.2.1, by simpa using (matrix_linear_eq_lem_8968 j hj).2.2.2.2⟩)
  have h_eq_hyp_8844 : B (constantSizeC k) ≤ E.constantC B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_le_hyp_12350)
  have h_lt_hyp_1466 : artinGaloisDef_10 (B (polynomialRingsDef_1060 ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ h_eq_hyp_8844) matrix_eq_zero_lem_168
  have hM' : logNorm M ≤ ((polynomialRingsDef_1060 ι κ Unit n s k x).k : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_lt_hyp_600.le)
  obtain ⟨q, hq, h_le_hyp_12064, core_arithmetic_eq_lem_7230⟩ := hM F _ J (hwf x) (complex_analytic_eq_lem_858 ι κ n s k x) (hτ1 ι κ Unit n s k x schemes_curves_mem_lem_272) h_lt_hyp_1466 M prop_fld_1538 hM'
  refine ⟨q, hq, h_le_hyp_12064, ?_⟩
  intro y e ρ h_step_hyp_28484 hρ h_step_hyp_18680
  obtain ⟨p, hp, σ, N, hpq, h_mem_hyp_2508, hkp, h_le_hyp_13218, prop_fld_854, h_step_hyp_58996⟩ := core_arithmetic_eq_lem_7230 _ _
    (hV polynomial_rings_eq_lem_5442 h_step_hyp_13094 F ι κ n s k hι hκ hn hnk hs (B (constantSizeC k)) J pl w g τ γ M q y e ρ x h_le_hyp_2628 hτ
      (fun j hj => ⟨(matrix_linear_eq_lem_8968 j hj).1, (matrix_linear_eq_lem_8968 j hj).2.1, (matrix_linear_eq_lem_8968 j hj).2.2.1⟩) h_step_hyp_28484 (fun i => (hρ i).1) h_step_hyp_18680 hA)
  refine ⟨p, hp, σ, hpq, h_mem_hyp_2508, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact h_step_hyp_9214 h1 h_step_hyp_19634 h1f h2 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(tot_deg_le_of_mvpoly_poly_lem_354 σ (ρ c)).trans (hρ c).1.1, witt_subspace_prop_of_mvpoly_poly_lem_138 c⟩) hkp h_le_hyp_13218 prop_fld_854
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [h_step_hyp_18680 i i.2]) hG (h_step_hyp_58996 _ hrep) hA

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
