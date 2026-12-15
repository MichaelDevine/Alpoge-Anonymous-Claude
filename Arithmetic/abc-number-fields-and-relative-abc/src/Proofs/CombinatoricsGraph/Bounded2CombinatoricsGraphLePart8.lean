import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (convexMeasureDef_52)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs376

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type}

theorem core_arithmetic_prop_lem_3512 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    artin_galois_eq_lem_548 (C := C) (ψ ∘ φ) = artin_galois_eq_lem_548 ψ ∘ artin_galois_eq_lem_548 φ := rfl

theorem abs_sum_le_lem_218 {σ C : Type} : artin_galois_eq_lem_548 (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : CoreArithmeticNs104 A n) (dep : ι → ℕ)

def absSumDef_24 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : MatrixLinearNs1568 K dep → ℤ) : MatrixLinearNs1568 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (IsConvexMeasureEqZeroPred14 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem abs_eq_lem_226 (u : ℤ) : absSumDef_24 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [absSumDef_24]
  | inr x => rfl

theorem core_arithmetic_eq_lem_25392 (τ : ι → ℝ≥0) (u : ℤ) :
    absSumDef_24 K dep u (fun β => core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = absSumDef_8 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem core_arithmetic_eq_lem_24540 (β : WittSubspaceNs122 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    IsConvexMeasureEqZeroPred14 K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem sum_mem_lem_912 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : MatrixLinearNs1568 K dep → ℤ)
    (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    absSumDef_24 K dep u c v (IsConvexMeasureEqZeroPred14 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (IsConvexMeasureEqZeroPred14 K dep β k) := by
  cases i with
  | zero => simp [absSumDef_24, IsConvexMeasureEqZeroPred14]
  | succ j =>
    rw [core_arithmetic_eq_lem_24540 β (by omega)]
    simp only [absSumDef_24]
    simp only [hi, ↓reduceIte]

theorem core_arithmetic_eq_lem_24956 [DecidableEq ι] (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (β : WittSubspaceNs122 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    absSumDef_24 K dep u (c + Pi.single β 1) =
      coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep β (c β + 1)) (IsConvexMeasureEqZeroPred14 K dep β (c β)) u ∘ absSumDef_24 K dep u c := by
  funext v x
  have hr := core_arithmetic_eq_lem_24540 (K := K) β hc
  simp only [Function.comp_apply, coreArithmeticDef_478]
  by_cases hx : x = IsConvexMeasureEqZeroPred14 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, sum_mem_lem_912 u c v β le_rfl hc.le, hr]
    simp only [absSumDef_24, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_diff_on_diff_eventually_hyp : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : WittSubspaceNs122 dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have coeff_ne_zero_of_val_lem : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [absSumDef_24]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_diff_on_diff_eventually_hyp.mpr h1, ↓reduceIte]
      · have h2 := mt h_diff_on_diff_eventually_hyp.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sum_le_of_prime_lem_18 [Fintype ι] [DecidableEq ι] (h_step_hyp_44012 : IsPrimeLePred4) {K : CoreArithmeticNs104 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs294 K dep τ) {q : Nat.Primes}
    (Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (core_arithmetic_exists_lem_630 : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) →
      CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (coreArithmeticDef_478 (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (IsConvexMeasureEqZeroPred14 K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : WittSubspaceNs122 dep → ℕ), (∀ β, c β ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) → ∑ β, c β = N →
      CombinatoricsGraphNs820 Z pt (artin_galois_eq_lem_548 (absSumDef_24 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨coreArithmeticDef_2274, -, hcomp, -⟩ := h_step_hyp_44012 Z pt IsConvexMeasureExistsPred82
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [abs_eq_lem_226, abs_sum_le_lem_218] using coreArithmeticDef_2274
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      simp [core_arithmetic_eq_lem_7230] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_hyp_138 : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_le_hyp_92 : ∀ β', c₀ β' ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_step_hyp_47032 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := h_step_hyp_47032 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (witt_subspace_eq_of_mvpoly_poly_lem_350.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
      omega
    have h_cont_hyp_126 := hcomp _ _ _ _ _ _ (ih c₀ h_le_hyp_92 h_sum_hyp_138) (core_arithmetic_exists_lem_630 β (c₀ β) htop)
    rw [← core_arithmetic_prop_lem_3512, ← core_arithmetic_eq_lem_24956 u c₀ β hQ, ← hsplit] at h_cont_hyp_126
    convert h_cont_hyp_126 using 1 <;> push_cast <;> ring

end CoreArithmeticNs376

open CoreArithmeticNs376 in
theorem core_arithmetic_eq_lem_9208 : IsCoreArithmeticEqPred2974 := by
  intro h_lt_hyp_570 h_step_hyp_44012 A n ι _ _ K dep τ h_eq_hyp_6874 h_step_hyp_22504 q Z pt u p δ IsConvexMeasureExistsPred82 hp hδ core_arithmetic_exists_lem_630
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := h_lt_hyp_570 K dep τ h_eq_hyp_6874 h_step_hyp_22504
  obtain ⟨-, hmono, -, -⟩ := h_step_hyp_44012 Z pt IsConvexMeasureExistsPred82
  have hN : ∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ K.Q ^ 15 :=
    calc ∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ ∑ _β : WittSubspaceNs122 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (witt_subspace_eq_of_mvpoly_poly_lem_350.combinatorics_graph_mem_of_ideal_lem_6 _).2.1
      _ = Fintype.card (CoreArithmeticStruct12 K dep) := by simp [CoreArithmeticStruct12, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1
  have hN' : ((∑ β : WittSubspaceNs122 dep, core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_hyp_126 := sum_le_of_prime_lem_18 h_step_hyp_44012 witt_subspace_eq_of_mvpoly_poly_lem_350 Z pt u IsConvexMeasureExistsPred82 (fun β i hi => core_arithmetic_exists_lem_630 β i hi) _
    (fun β => core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (fun _ => le_rfl) rfl
  rw [core_arithmetic_eq_lem_25392] at h_cont_hyp_126
  exact hmono _ _ _ _ _ h_cont_hyp_126 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs3910

variable {A : ConvexMeasureReductionNs} {q : Nat.Primes}

theorem core_arithmetic_le_lem_3816 (m : ℕ) (y y' : A.M.F) :
    dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1214 y y') (Nat.cast_nonneg m)

theorem core_arithmetic_le_lem_4984 (g : SchemesCurvesNs400) (m : ℕ) (y : A.M.F) :
    dist (g • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • y) = (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (g • y)) :=
    (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • y) y ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y)).1.symm.trans
      (congrArg (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g (m : ℝ≥0) y))
  rw [h]
  exact core_arithmetic_le_lem_3816 m (g • y) y

end CoreArithmeticNs3910

open CoreArithmeticNs3910 in
theorem core_arithmetic_eq_lem_23494 : IsCoreArithmeticEqPred2220 := by
  intro val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4644 val_fld_2834 val_fld_2424 val_fld_3934 A n ι _ _ K dep τ hK hS R q m hG
  have h_eq_hyp_7860 := val_fld_5784 K dep τ hK hS
  have h_eq_hyp_4872 := val_fld_3550 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have h_eq_hyp_6070 : ∀ α, K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep α := fun α => (h_eq_hyp_7860.size α).2
  have sumDef_588 : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K hK).2 R.Z (matrix_linear_le_lem_4 K dep) R.val_fld_160 h_eq_hyp_7860.card.1).1 h_eq_hyp_6070 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_le_hyp_3366 : 1 ≤ K.coreArithmeticDef_1504 60 := hK.core_arithmetic_le_lem_5704 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := val_fld_3934 K dep τ hK hS q R.Z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.coreArithmeticDef_1504 59) hloc (div_nonneg hK.normDef_24.1.le (hK.core_arithmetic_le_lem_4584 20).le)
      (mul_nonneg hm (hK.convex_measure_lt_lem_126 59).le) hG.step
    have hB := (val_fld_2424 R.Z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.IsConvexMeasureExistsPred2 q m) hL
    have h5 := val_fld_2834 K hK R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) (absAbsDef_14 K dep τ) R.y₀ R.yp (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
      100 100 1 1 sumDef_588 R.val_fld_4074 R.detDef_6.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_eq_hyp_4872.coreArithmeticDef_324]
    have hd : dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • R.yp)) (R.IsConvexMeasureExistsPred2 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1)) :=
      (core_arithmetic_le_lem_3816 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.coreArithmeticDef_1504 59) = m * K.coreArithmeticDef_1504 44 := by
      rw [mul_left_comm, hK.core_arithmetic_eq_lem_15244 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_le_hyp_5894 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.coreArithmeticDef_1504 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_le_hyp_5664 : K.coreArithmeticDef_1504 44 ≤ K.lam :=
        (hK.convex_measure_le_lem_3740 (i := 0) (j := 44) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
      have h_le_hyp_4054 : K.coreArithmeticDef_1504 60 ≤ K.lam :=
        (hK.convex_measure_le_lem_3740 (i := 0) (j := 60) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_le_hyp_5894 hK.tendsto_eventually_lem_46.le
      linarith [hK.convex_measure_eventually_lem_86]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.core_arithmetic_eq_lem_16542 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.normDef_24.1.le (by norm_num) (by linarith)
    refine (val_fld_2424 R.Z (R.IsConvexMeasureExistsPred2 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_eq_hyp_9392 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_eq_hyp_9392]
  ·
    intro g hoff
    have h_step_hyp_58742 : ConvexMeasureNs2086 (R.Z ∘ Prod.map Sum.inl id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl)) 0 :=
      Arithmetic2.E.core_arithmetic_eq_lem_19060.1 R.Z _ 0 R.val_fld_160
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_step_hyp_21830 : K.S.ConvexMeasureNs1988 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((val_fld_4644 K hK).2 _ (matrix_linear_le_lem_4 K dep ∘ Sum.inl) h_step_hyp_58742 h_eq_hyp_7860.card.2.1).1 (fun α => h_eq_hyp_6070 _) 10
        (by norm_num)
    have analyticMatrixDef : IsCoreArithmeticPropPred62 id (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g (R.Z ∘ Prod.map Sum.inl id)) (matrix_linear_exists_lem_20 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (val_fld_5506 K hK (R.Z ∘ Prod.map Sum.inl id) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) g (IsAbsLePred194 K dep τ) R.y₀ (K.coreArithmeticDef_1504 60) 99 1 1
      (fun α => hloc _) h_step_hyp_20590 analyticMatrixDef R.val_fld_2600
    have h3 := val_fld_2834 K hK (R.Z ∘ Prod.map Sum.inl id) (K.polynomial_rings_eq_lem_4394 (CoreArithmeticStruct12 K dep)) (IsAbsLePred194 K dep τ) (IsAbsLePred194 K dep τ)
      (g • R.y₀) R.y₀ (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60) 99 100 1 1 h_step_hyp_21830 h2 R.val_fld_2600 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.coreArithmeticDef_1504 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (core_arithmetic_le_lem_4984 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := val_fld_2834 K hK R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) (absDef_20 K dep τ) R.y₀ R.y₀ (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
      100 100 1 1 sumDef_588 R.val_fld_4074 R.val_fld_4074 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by
      have h := dist_nonneg (x := (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 R.y₀) (y := Chain2.o)
      rwa [Place.abs_eq_zero_lem_38] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.IsSchemesCurvesNeZeroPred10.1]
    unfold IsLogLePred8 CoreArithmeticLawsNs.IsConvexMeasureExistsPred2
    rw [Place.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254) = (m * Real.log (q : ℕ)) * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by ring
      _ ≤ K.L * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (tac_step_4 K.S (absDef_20 K dep τ) 0 + K.coreArithmeticDef_1504 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.core_arithmetic_lt_lem_774.le
      _ = K.L * tac_step_4 K.S (absDef_20 K dep τ) 0 + K.coreArithmeticDef_1504 73 * K.J := by rw [mul_add, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_le_hyp_2322 : K.coreArithmeticDef_1504 73 ≤ K.lam :=
            (hK.convex_measure_le_lem_3740 (i := 0) (j := 73) (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
          have h_dvd_hyp_98 := hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_dvd_hyp_98
          have h_le_hyp_4776 : K.coreArithmeticDef_1504 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.tendsto_eventually_lem_46]) hK.core_arithmetic_le_lem_4924.le
          linarith [h_eq_hyp_4872.all]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
