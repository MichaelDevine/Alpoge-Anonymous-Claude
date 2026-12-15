import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (IsWittSubspaceLePred124)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CombinatoricsGraphNs148

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combinatorics_graph_le_lem_2178 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) : K.val_fld_6270 + K.S.artinGaloisDef_1300 ≤ K.L := by
  have h1 := hK.IsSchemesCurvesNeZeroPred10.2.2.1
  have h2 := hK.core_arithmetic_le_lem_16 hK.core_arithmetic_le_lem_4924.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem combinatorics_graph_le_lem_2046 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) : 2 * K.val_fld_6270 ≤ K.L := by
  have h1 := hK.IsSchemesCurvesNeZeroPred10.2.2.1
  have h2 := hK.core_arithmetic_le_lem_16 hK.core_arithmetic_le_lem_4924.le (show 13 < 60 by norm_num)
  have h3 := hK.IsSchemesCurvesNeZeroPred10.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem combinatorics_graph_le_lem_1882 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) : K.L ≤ K.J :=
  div_le_self hK.core_arithmetic_le_lem_4924.le (hK.convex_measure_le_lem_26 13)

theorem combinatorics_graph_prop_lem_954 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (artin_galois_le_lem_818 : CoreArithmeticStruct174 K) {c : ℕ} (y : A.M.F)
    (hy : K.ConvexMeasureNs408 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.AbelianHeightsNs112 (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine artin_galois_le_lem_818.low _ _ (artin_galois_le_lem_818.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.prop_fld_278; omega) (by omega)

theorem log_le_lem_1350 (val_fld_5904 : CoreArithmeticNs2080) {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.CoreArithmeticNs1444) (artin_galois_le_lem_818 : CardStruct28 K.S) (matrix_linear_iff_lem_120 : CombinatoricsGraphNs294 K dep τ) (R : CoreArithmeticLawsNs K dep τ) (x : CoreArithmeticStruct12 K dep) :
    K.S.ConvexMeasureNs2124 K.μ fun P => (x.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 x.2) + K.val_fld_6270 ≤
        matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      CombinatoricsGraphNs820 (X := A.X P.1) R.Z ((A.mvpoly_poly_coeff_ne_zero_lem P.1).nu_2 ((m : ℝ≥0) • R.yp))
        (artin_galois_eq_lem_548 (coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) (IsConvexMeasureEqZeroPred14 K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 x.1)).2.1
    have matrix_linear_eq_zero_lem_1390 : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have coeff_ne_zero_of_val_lem : IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1) ≠ IsConvexMeasureEqZeroPred14 K dep x.1 x.2 := by
      intro h
      have := (matrix_linear_iff_lem_120.core_arithmetic_eq_lem_23774 _ _ _ _ hi1 matrix_linear_eq_zero_lem_1390 h).2
      omega
    have h_step_hyp_50916 : WittSubspaceNs18.int (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) = WittSubspaceNs18.int (IsConvexMeasureEqZeroPred14 K dep x.1 x.2) :=
      (matrix_linear_iff_lem_120.kind.1 _ _).trans (matrix_linear_iff_lem_120.kind.1 _ _).symm
    have val_fld_2332 : matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 x.2) + 2 * K.val_fld_6270 ≤
        matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [matrix_linear_iff_lem_120.prop_fld_2016 _ _ matrix_linear_eq_zero_lem_1390, matrix_linear_iff_lem_120.prop_fld_2016 _ _ hi1]
      have := combinatorics_graph_le_lem_2046 hK
      push_cast
      linarith
    have e1 : (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1), j)) =
        IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => matrix_linear_iff_lem_120.prop_fld_1684 _ _ j hx
    have e0 : (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep x.1 x.2, j)) = IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 x.1) x.2 :=
      funext fun j => matrix_linear_iff_lem_120.prop_fld_1684 _ _ j (Nat.le_of_succ_le hx)
    have hint : IsConvexMeasureLePred8 (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => absAbsDef_14 K dep τ (IsConvexMeasureEqZeroPred14 K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact matrix_linear_iff_lem_120.abs_lt_lem_508 x.1 x.2
    exact artin_galois_le_lem_818.mono (val_fld_5904 K hK R.Z (matrix_linear_le_lem_4 K dep) _ _ (absAbsDef_14 K dep τ) R.yp R.val_fld_160
      (fun δ => (matrix_linear_iff_lem_120.size δ).2) matrix_linear_iff_lem_120.card.1 coeff_ne_zero_of_val_lem h_step_hyp_50916 val_fld_2332 R.detDef_6.1 R.detDef_6.2 hint) le_rfl
      fun P _ h _ => h
  · exact artin_galois_le_lem_818.mono (artin_galois_le_lem_818.of_forall (q := fun _ => True) fun _ _ => trivial) hK.core_arithmetic_le_lem_5734
      fun _ _ _ h => absurd h hx

end CombinatoricsGraphNs148

open CombinatoricsGraphNs148 in
theorem combinatorics_graph_eq_lem_1834 : IsCoreArithmeticEqPred794 := by
  intro val_fld_2900 transfer val_fld_5784 core_arithmetic_eq_lem_6156 val_fld_5904 A n ι _ _ K dep τ hN hS R abs_ne_zero_lem_284 M h_le_hyp_14950 hM hMb
  have artin_galois_le_lem_818 := val_fld_2900 K.S
  have matrix_linear_iff_lem_120 := val_fld_5784 K dep τ hN hS
  have mk := core_arithmetic_eq_lem_6156 K hN
  have hμ := hN.core_arithmetic_le_lem_5734
  have h_ne_zero_hyp_608 := hN.coreArithmeticDef_1400.1
  have h_step_hyp_36690 := hN.core_arithmetic_le_lem_1576
  have h_step_hyp_55878 := artin_galois_le_lem_818.all (Finset.univ : Finset (CoreArithmeticStruct12 K dep)) K.μ _
    fun x _ => log_le_lem_1350 val_fld_5904 hN artin_galois_le_lem_818 matrix_linear_iff_lem_120 R x
  have h_eq_hyp_7232 := artin_galois_le_lem_818.all (Finset.range K.j₀) (K.S.coreArithmeticDef_1400 + K.S.coreArithmeticDef_1400)
    (fun l P => A.B.suppSumDef P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.suppSumDef P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.card_eq_lem_300.2.2 l (Finset.mem_range.1 hl).le).1
      have h_eq_hyp_6422 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.prop_fld_278; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have h_eq_hyp_3354 := mk.low _ _ h_eq_hyp_6422 (Nat.pow_le_pow_right hQ (by norm_num))
      exact artin_galois_le_lem_818.and
        (artin_galois_le_lem_818.mono (transfer K.S _ _ (combinatorics_graph_prop_lem_954 hN mk _ hU le_rfl) h_eq_hyp_3354).2.2 le_rfl
          fun _ _ h => h.1)
        (artin_galois_le_lem_818.mono (transfer K.S _ _ (combinatorics_graph_prop_lem_954 hN mk _ h_eq_hyp_6422 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.AbelianHeightsNs112 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.card_eq_lem_300.2.2 0 (Nat.zero_le _)).1
    rw [R.card_eq_lem_300.1] at h0
    exact combinatorics_graph_prop_lem_954 hN mk _ h0 (by norm_num)
  have h_step_hyp_5954 := artin_galois_le_lem_818.all abs_ne_zero_lem_284.toFinset K.S.coreArithmeticDef_1400
    (fun ω P => A.B.suppSumDef P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => artin_galois_le_lem_818.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.prop_fld_1918 ω).1 (hN.core_arithmetic_le_lem_702 200))).2.2 le_rfl fun _ _ h => h.1
  have h_eq_hyp_8244 := artin_galois_le_lem_818.depth M (K.Q * K.J) hM hMb
  have zmodZmodDef_176 := artin_galois_le_lem_818.and (artin_galois_le_lem_818.and (artin_galois_le_lem_818.and h_step_hyp_55878 h_eq_hyp_7232) h_step_hyp_5954) h_eq_hyp_8244
  have h_le_hyp_1164 := hN.core_arithmetic_le_lem_4584 15
  have hU : ((Finset.univ : Finset (CoreArithmeticStruct12 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast matrix_linear_iff_lem_120.card.2.1
  have h_step_hyp_9322 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.core_arithmetic_le_lem_48 (show 1 ≤ 15 by norm_num)
  have h_le_hyp_5894 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.core_arithmetic_le_lem_4584 2]) (hN.witt_subspace_le_of_submodule_lem_4 (show 2 < 15 by norm_num))
  have hC : (abs_ne_zero_lem_284.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le abs_ne_zero_lem_284).trans h_le_hyp_14950) h_step_hyp_9322
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have h_le_hyp_10838 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.core_arithmetic_le_lem_48 (show 1 ≤ 20 by norm_num))
      hN.core_arithmetic_le_lem_4924.le).trans hN.core_arithmetic_le_lem_3890
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC h_step_hyp_36690 h_ne_zero_hyp_608 h_le_hyp_1164.le
  have matrix_linear_le_lem_2088 : ((Finset.range K.j₀).card : ℝ) * (K.S.coreArithmeticDef_1400 + K.S.coreArithmeticDef_1400) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.coreArithmeticDef_1400 + K.S.coreArithmeticDef_1400)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.core_arithmetic_le_lem_4584 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right h_le_hyp_5894 hμ
  have matrix_linear_lt_lem_352 : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.core_arithmetic_le_lem_2252]) h_step_hyp_9322) hμ
  have h_le_hyp_11280 := mul_le_mul_of_nonneg_right (hN.witt_subspace_le_of_submodule_lem_4 (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, h_step_hyp_1450⟩, hPc⟩, h_eq_hyp_4996⟩ := artin_galois_le_lem_818.card_exists_fld zmodZmodDef_176 (hN.card_le_lem_334 (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.artinGaloisDef_1300 := (K.S.hP P hP).2
  have h_log_lt_hyp_62 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have h_mem_hyp_3538 := combinatorics_graph_le_lem_2178 hN
  have h_coeff_eq_hyp_4 := combinatorics_graph_le_lem_1882 hN
  have hzJ := hN.IsSchemesCurvesNeZeroPred10.2.2.1
  have hzs := hN.IsSchemesCurvesNeZeroPred10.1
  have hpos : 0 ≤ (K.L - K.val_fld_6270) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_log_lt_hyp_62.le
  have hhi : (⌊(K.L - K.val_fld_6270) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.val_fld_6270 :=
    (le_div_iff₀ h_log_lt_hyp_62).1 (Nat.floor_le hpos)
  have hlo : K.L - K.val_fld_6270 <
      ((⌊(K.L - K.val_fld_6270) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_log_lt_hyp_62).1 (Nat.lt_floor_add_one _)
  have h_lt_hyp_344 : 0 < ⌊(K.L - K.val_fld_6270) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_log_lt_hyp_62).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.val_fld_6270) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.coreArithmeticDef_804 P hP).2, h_lt_hyp_344, by linarith, hhi, fun β i hi => ?_,
      fun l hl => h_step_hyp_1450 l (Finset.mem_range.2 hl)⟩, h_eq_hyp_4996,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (matrix_linear_iff_lem_120.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1)
  have val_fld_2332 : (⌊(K.L - K.val_fld_6270) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β i) + K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) := by
    rw [matrix_linear_iff_lem_120.prop_fld_2016 β i hi1.le, matrix_linear_iff_lem_120.prop_fld_2016 β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ val_fld_2332 (by linarith)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
