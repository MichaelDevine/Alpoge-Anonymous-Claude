module
public import Proofs.PolynomialRings.LogCotangentSumEq32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs564
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_of_finrank_lem {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ IsCoeffNatDegTotDegLePred G g ∧ 1 ≤ IsCoeffNatDegTotDegLePred G g ∧ g ≤ fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g ∧
      G (G g) ≤ fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g ∧ fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g ≤ polynomialRingsDef_208 G g ∧
      polynomialRingsDef_208 G g ≤ polynomialRingsDef_804 G g ∧ fourCycleEndpoints G g ≤ cardAbsDef G g ∧ 2 * polynomialRingsDef_804 G g ≤ cardAbsDef G g ∧
      G (G g) ≤ cardAbsDef G g ∧ cardDef_50 G g ≤ G' g ∧ 2 * cardAbsDef G g ≤ G' g ∧
      (fourCycleEndpoints G g + 1) ^ g * (2 * cardAbsDef G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := CoreArithmeticNs78.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.core_arithmetic_le_lem_2840 g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.core_arithmetic_le_lem_2330 hi le_rfl)
  have l1 : g < G g := hG.core_arithmetic_le_lem_36 g
  have sqrtNormIntegralDef : G g < G (G g) := hG.core_arithmetic_le_lem_36 _
  have core_arithmetic_le_lem_1308 : G (G g) < IsCoeffNatDegTotDegLePred G g := hG.core_arithmetic_le_lem_36 _
  have core_arithmetic_le_lem_2090 : fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g < polynomialRingsDef_208 G g := hG.core_arithmetic_le_lem_36 _
  have core_arithmetic_le_lem_6338 : polynomialRingsDef_208 G g < polynomialRingsDef_804 G g := hG.core_arithmetic_le_lem_36 _
  have core_arithmetic_le_lem_4034 : 2 * polynomialRingsDef_804 G g + 1 ≤ (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) :=
    Nat.le_self_pow (by omega) _
  have core_arithmetic_le_lem_1406 : (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) < cardAbsDef G g := by
    unfold cardAbsDef IsMatrixLinearLePred68
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.core_arithmetic_le_lem_36 _)
  have h_dvd_hyp_108 : fourCycleEndpoints G g ≤ fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [fourCycleEndpoints, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (fourCycleEndpoints G g) hg
      omega
  have d3 : IsCoeffNatDegTotDegLePred G g ≤ G^[3] g := le_rfl
  have witt_subspace_eq_lem_3180 : fourCycleEndpoints G g ≤ G^[4] g := hG.artin_galois_le_of_nat_deg_lem d3 (hG.core_arithmetic_le_lem_262 3 g)
  have witt_subspace_le_lem_560 : fourCycleEndpoints G g * g ≤ G^[5] g := hG.tensor_liouville_le_lem_8 witt_subspace_eq_lem_3180 (hG.core_arithmetic_le_lem_262 4 g)
  have core_arithmetic_eq_lem_5898 : fourCycleEndpoints G g * g + IsCoeffNatDegTotDegLePred G g ≤ G^[6] g := hG.log_le_lem_14 witt_subspace_le_lem_560 (hG.up d3 (by norm_num))
  have matrix_linear_eq_zero_lem_944 : polynomialRingsDef_208 G g ≤ G^[7] g := hG.abelian_heights_le_lem_2 core_arithmetic_eq_lem_5898
  have val_fld_5732 : polynomialRingsDef_804 G g ≤ G^[8] g := hG.abelian_heights_le_lem_2 matrix_linear_eq_zero_lem_944
  have artin_galois_le_lem_2288 : 2 * polynomialRingsDef_804 G g ≤ G^[9] g := hG.tensor_liouville_le_lem_8 (c (n := 2) (i := 8) (by norm_num) (by norm_num)) val_fld_5732
  have h_step_hyp_32394 : 2 * polynomialRingsDef_804 G g + 1 ≤ G^[10] g := hG.log_le_lem_14 artin_galois_le_lem_2288 (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have h_eq_hyp_9614 : polynomialRingsDef_804 G g + 1 ≤ G^[10] g :=
    hG.up (hG.log_le_lem_14 val_fld_5732 (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) ≤ G^[11] g := hG.artin_galois_le_of_nat_deg_lem h_step_hyp_32394 h_eq_hyp_9614
  have h_step_hyp_14968 : 2 * (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) ≤ G^[12] g :=
    hG.tensor_liouville_le_lem_8 (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have h_step_hyp_50530 : 2 * (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) + 2 ≤ G^[13] g :=
    hG.log_le_lem_14 h_step_hyp_14968 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have h_step_hyp_50260 : G (2 * (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) + 2) +
      (2 * polynomialRingsDef_804 G g + 1) ^ (polynomialRingsDef_804 G g + 1) ≤ G^[15] g :=
    hG.log_le_lem_14 (hG.abelian_heights_le_lem_2 h_step_hyp_50530) (hG.up p11 (by norm_num))
  have h_le_hyp_11568 : cardAbsDef G g ≤ G^[16] g := hG.abelian_heights_le_lem_2 h_step_hyp_50260
  have h_le_hyp_10626 : cardAbsDef G g + 2 ≤ G^[17] g := hG.log_le_lem_14 h_le_hyp_11568 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have h_le_hyp_11968 : cardAbsDef G g + 4 ≤ G^[17] g := hG.log_le_lem_14 h_le_hyp_11568 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have h_le_hyp_8368 : cardDef_50 G g ≤ G^[19] g := hG.abelian_heights_le_lem_2 (hG.artin_galois_le_of_nat_deg_lem h_le_hyp_10626 h_le_hyp_11968)
  have h_lt_hyp_448 : 2 * cardAbsDef G g ≤ G^[17] g := hG.tensor_liouville_le_lem_8 (c (n := 2) (i := 16) (by norm_num) (by norm_num)) h_le_hyp_11568
  have h_le_hyp_14382 : 2 * cardAbsDef G g + 1 ≤ G^[18] g := hG.log_le_lem_14 h_lt_hyp_448 (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have h_le_hyp_112 : fourCycleEndpoints G g + 1 ≤ G^[17] g :=
    hG.up (hG.log_le_lem_14 witt_subspace_eq_lem_3180 (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have h_le_hyp_6548 : (fourCycleEndpoints G g + 1) ^ g ≤ G^[19] g := hG.up (hG.artin_galois_le_of_nat_deg_lem h_le_hyp_112 (hG.core_arithmetic_le_lem_262 17 g)) (by norm_num)
  have h_le_hyp_12814 : (2 * cardAbsDef G g + 1) ^ g ≤ G^[19] g := hG.artin_galois_le_of_nat_deg_lem h_le_hyp_14382 (hG.core_arithmetic_le_lem_262 18 g)
  have h_le_hyp_11038 : (fourCycleEndpoints G g + 1) ^ g * (2 * cardAbsDef G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h_le_hyp_6548 h_le_hyp_12814) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, core_arithmetic_le_lem_1308.le, by omega, by omega, by omega, core_arithmetic_le_lem_2090.le, core_arithmetic_le_lem_6338.le, by omega, by omega, by omega,
    hL.le h_le_hyp_8368 (by norm_num), hL.le h_lt_hyp_448 (by norm_num), hL.le h_le_hyp_11038 (by norm_num)⟩

end PolynomialRingsNs564
end Corollaries.LogCotangent
