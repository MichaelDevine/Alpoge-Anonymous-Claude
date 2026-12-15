import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combinatorics_graph_le_lem_2178 {K : CoreArithmeticNs104 d n} (hK : K.CoreArithmeticNs1444) : K.val_fld_6270 + K.S.artinGaloisDef_1300 ≤ K.L := by
  have h1 := hK.IsSchemesCurvesNeZeroPred10.2.2.1
  have h2 := hK.core_arithmetic_le_lem_16 hK.core_arithmetic_le_lem_4924.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem combinatorics_graph_le_lem_1882 {K : CoreArithmeticNs104 d n} (hK : K.CoreArithmeticNs1444) : K.L ≤ K.J :=
  div_le_self hK.core_arithmetic_le_lem_4924.le (hK.convex_measure_le_lem_26 13)

theorem combinatorics_graph_prop_lem_782 {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.CoreArithmeticNs1444) (matrix_linear_iff_lem_120 : CombinatoricsGraphNs294 K dep τ)
    (R : CoreArithmeticLawsNs K dep τ) (β : WittSubspaceNs122 dep) (i : ℕ) (hi : i + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) :
    K.CoreArithmeticStruct466 R.Z (matrix_linear_le_lem_4 K dep) (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep β i) (absAbsDef_14 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
  have matrix_linear_eq_zero_lem_1390 : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.val_fld_160, fun δ => (matrix_linear_iff_lem_120.size δ).2, matrix_linear_iff_lem_120.card.1, ?_, ?_, R.detDef_6.1, R.detDef_6.2, ?_, matrix_linear_iff_lem_120.sum.2.1⟩
  · intro h
    have := (matrix_linear_iff_lem_120.core_arithmetic_eq_lem_23774 β β (i + 1) i hi1 matrix_linear_eq_zero_lem_1390 h).2
    omega
  · rw [matrix_linear_iff_lem_120.prop_fld_2016 β i matrix_linear_eq_zero_lem_1390, matrix_linear_iff_lem_120.prop_fld_2016 β (i + 1) hi1]
    have h1 := combinatorics_graph_le_lem_2178 hK
    have h2 := hK.IsSchemesCurvesNeZeroPred10.2.1
    push_cast
    linarith
  · have e1 : (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep β (i + 1), j)) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) (i + 1) :=
      funext fun j => matrix_linear_iff_lem_120.prop_fld_1684 β (i + 1) j hi
    have e0 : (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep β i, j)) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 β) i :=
      funext fun j => matrix_linear_iff_lem_120.prop_fld_1684 β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact matrix_linear_iff_lem_120.abs_lt_lem_508 β i
end

theorem combinatorics_graph_eq_lem_1834 : IsCoreArithmeticEqPred794 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5784 core_arithmetic_eq_lem_6156 val_fld_5904 A d n ι _ _ K dep τ hK hS R abs_ne_zero_lem_284 M h_le_hyp_14950 hM hMb
  obtain ⟨-, -, -, -, -, -, -, combinatorics_graph_eq_lem_2742, combinatorics_graph_eq_lem_4248, prime_card_exists_lem, combinatorics_graph_eq_lem_1764, log_prime_card_le_lem_8, -, prime_card_le_lem_8, -⟩ := core_arithmetic_prop_lem_3032.coprimeDef_2
  obtain ⟨-, -, -, transfer, -⟩ := core_arithmetic_prop_lem_3032.rep
  have hN := hK.num
  have matrix_linear_iff_lem_120 := val_fld_5784 K dep τ hN hS
  have artin_galois_le_lem_818 := core_arithmetic_eq_lem_6156 K hN
  have hμ := hN.core_arithmetic_le_lem_5734
  have h_step_hyp_55878 := prime_card_exists_lem K.S (Finset.univ : Finset (CoreArithmeticStruct12 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 x.2) + K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → CombinatoricsGraphNs820 (A := A) (q := P) R.Z ((A.pl P).nu_2 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1))
          (v (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (IsConvexMeasureEqZeroPred14 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1)
      · exact combinatorics_graph_eq_lem_2742 K.S _ _ _ _ (val_fld_5904 K hK R.Z (matrix_linear_le_lem_4 K dep) _ _ (absAbsDef_14 K dep τ) R.yp
          (combinatorics_graph_prop_lem_782 hN matrix_linear_iff_lem_120 R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact combinatorics_graph_eq_lem_2742 K.S 0 _ _ _ (log_prime_card_le_lem_8 K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.AbelianHeightsNs112 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine artin_galois_le_lem_818.low _ _ (artin_galois_le_lem_818.smul (K.Q ^ 24) 1 R.y₀ R.val_fld_4074.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num)
  have h_step_hyp_5954 := prime_card_exists_lem K.S abs_ne_zero_lem_284.toFinset K.S.coreArithmeticDef_1400
    (fun ω P => A.suppSumDef P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => combinatorics_graph_eq_lem_2742 K.S _ _ _ _
      (transfer K.S _ _ hy₀ (artin_galois_le_lem_818.low 1 _ (R.prop_fld ω).1 (hN.core_arithmetic_le_lem_702 60))) le_rfl fun P _ h => h.1
  have h_eq_hyp_8244 := prime_card_le_lem_8 K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have zmodZmodDef_176 := combinatorics_graph_eq_lem_4248 K.S _ _ _ _ (combinatorics_graph_eq_lem_4248 K.S _ _ _ _ h_step_hyp_55878 h_step_hyp_5954) h_eq_hyp_8244
  have hU : ((Finset.univ : Finset (CoreArithmeticStruct12 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast matrix_linear_iff_lem_120.card.2.1
  have h_le_hyp_1164 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.core_arithmetic_le_lem_48 (show 1 ≤ 15 by norm_num)
  have hC : (abs_ne_zero_lem_284.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le abs_ne_zero_lem_284).trans h_le_hyp_14950) h_le_hyp_1164
  have h_le_hyp_12794 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.core_arithmetic_le_lem_48 (show 1 ≤ 20 by norm_num)
  have h_le_hyp_10838 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right h_le_hyp_12794 hN.core_arithmetic_le_lem_4924.le).trans hN.core_arithmetic_le_lem_3890
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.core_arithmetic_le_lem_2252]) hμ
  have h_eq_hyp_5566 := mul_le_mul_of_nonneg_right hU hμ
  have h_step_hyp_9172 := mul_le_mul hC hN.coreArithmeticDef_1400.2.1 hN.coreArithmeticDef_1400.1 (hN.core_arithmetic_le_lem_4584 15).le
  have h_le_hyp_11280 := mul_le_mul_of_nonneg_right (hN.witt_subspace_le_of_submodule_lem_4 (show 15 < 60 by norm_num)) hμ
  have h_step_hyp_13568 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.core_arithmetic_le_lem_4584 15).le hμ
  obtain ⟨q, hq, ⟨h_mem_hyp_2486, h_ne_zero_hyp_136⟩, h_dvd_hyp_212, -⟩ := combinatorics_graph_eq_lem_1764 K.S _ _ zmodZmodDef_176 (hN.card_le_lem_334 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.artinGaloisDef_1300 := (K.S.hP q hq).2
  have h_log_lt_hyp_62 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_mem_hyp_3538 := combinatorics_graph_le_lem_2178 hN
  have h_eq_hyp_3706 := hN.IsSchemesCurvesNeZeroPred10.2.1
  have hzJ := hN.IsSchemesCurvesNeZeroPred10.2.2.1
  have h_coeff_eq_hyp_4 := combinatorics_graph_le_lem_1882 hN
  have hpos : 0 ≤ (K.L - K.val_fld_6270) / Real.log (q : ℕ) := div_nonneg (by linarith) h_log_lt_hyp_62.le
  have hhi : (⌊(K.L - K.val_fld_6270) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.val_fld_6270 :=
    (le_div_iff₀ h_log_lt_hyp_62).1 (Nat.floor_le hpos)
  have hlo : K.L - K.val_fld_6270 < ((⌊(K.L - K.val_fld_6270) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_log_lt_hyp_62).1 (Nat.lt_floor_add_one _)
  have h_lt_hyp_344 : 0 < ⌊(K.L - K.val_fld_6270) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_log_lt_hyp_62).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.val_fld_6270) / Real.log (q : ℕ)⌋₊, ⟨hq, h_lt_hyp_344, by linarith, hhi, fun β i hi => ?_⟩, h_dvd_hyp_212,
    fun ω hω => h_ne_zero_hyp_136 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1)
  have val_fld_2332 : (⌊(K.L - K.val_fld_6270) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β i) + K.val_fld_6270 ≤
      matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) := by
    rw [matrix_linear_iff_lem_120.prop_fld_2016 β i hi1.le, matrix_linear_iff_lem_120.prop_fld_2016 β (i + 1) hi1]
    push_cast
    linarith
  exact h_mem_hyp_2486 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ val_fld_2332 (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])

end Arithmetic2.E.CoreArithmeticNs3364
