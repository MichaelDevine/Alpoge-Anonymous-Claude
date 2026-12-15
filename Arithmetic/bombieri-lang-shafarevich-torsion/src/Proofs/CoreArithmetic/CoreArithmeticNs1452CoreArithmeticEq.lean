import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart9
import Proofs.CoreArithmetic.NeronCoreArithmeticStruct526

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.CoreArithmeticNs3868 Arithmetic2.V.EffectiveForm Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256 CoreArithmeticNs2522
open scoped Nat

theorem core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526 := by
  have h_eq_hyp_1110 := complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
  have h_step_hyp_1060 : IsMatrixDetDerivExistsPred := core_arithmetic_eq_lem_17570 WittSubspaceNs1154.witt_subspace_eq_lem_2102
  have hU := matrix_linear_eq_lem_12656 artin_galois_eq_lem_10132
  have hT := artin_galois_eq_lem_2316 hU
  exact ⟨artin_galois_eq_lem_6680, artin_galois_eq_lem_9372, schemes_curves_eq_lem_2848,
    artin_galois_eq_lem_8454
      (core_arithmetic_prop_lem_3686 (artin_galois_eq_lem_10044 artin_galois_eq_lem_864))
      (prime_eq_lem_128 (artin_galois_prop_lem_348 artin_galois_eq_lem_788 hT))
      (artin_galois_eq_lem_10314 (coeff_mem_lem_126 hU) (artin_galois_eq_lem_5714
        (artin_galois_eq_lem_828 hU artin_galois_eq_lem_788 hT)))
      (val_le_lem_140 (matrix_linear_eq_lem_10862 artin_galois_eq_lem_9722 hU)),
    core_arithmetic_eq_lem_3930 (polynomial_rings_eq_lem_3950 convex_measure_eq_lem_7588),
    schemes_curves_prop_lem_882 convex_measure_eq_lem_7588 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448 h_step_hyp_1060
      core_arithmetic_eq_lem_17254
      (polynomial_rings_prop_lem_850 WittSubspaceNs1154.witt_subspace_eq_lem_2102 matrix_linear_ne_zero_lem_318 polynomial_rings_eq_lem_7242)
      core_arithmetic_eq_lem_6394 (polynomial_rings_eq_lem_1336 core_arithmetic_exists_lem_246
        (fun _ => ⟨2, two_pos, fun _ hM hd => polynomial_rings_ne_zero_lem_334 hM (even_iff_two_dvd.mpr hd)⟩)
        matrix_linear_eq_lem_6734 h_eq_hyp_1110 h_step_hyp_1060 (matrix_linear_eq_lem_2038 matrix_linear_eq_lem_6734 h_eq_hyp_1110))
      complex_analytic_eq_lem_360 matrix_linear_eq_lem_2038 artin_galois_eq_lem_1522 complex_analytic_eq_lem_768
      polynomial_rings_eq_lem_1660 artin_galois_eq_lem_136 core_arithmetic_eq_lem_6126,
    core_arithmetic_eq_lem_14182, artin_galois_ne_zero_lem_20, core_arithmetic_eq_lem_16390, polynomial_rings_eq_lem_5558,
    artin_galois_eq_lem_6446, core_arithmetic_eq_lem_22028⟩

noncomputable def coreArithmeticDef_2684 : ℕ → ℕ :=
  coreArithmeticDef_2638 coreArithmeticDef_1608 coreArithmeticDef_644 coreArithmeticDef_318 (fun _ => 4) (fun _ => 12) coreArithmeticDef_1674

theorem core_arithmetic_eq_lem_22830 : IsArtinGaloisLtPred40 coreArithmeticDef_2684 coreArithmeticDef_2858 coreArithmeticDef_1120 IsCoreArithmeticLePred416 :=
  core_arithmetic_eq_lem_11258 (core_arithmetic_eq_lem_25008 computable_le_lem_28.1.1 computable_le_lem_28.1.2.1
    (B := coreArithmeticDef_318) core_arithmetic_eq_lem_2198 core_arithmetic_lt_lem_668
    (core_arithmetic_lt_lem_12 core_arithmetic_eq_lem_18034 WittSubspaceNs1154.witt_subspace_eq_lem_2032) computable_le_lem_28.1.2.2)
    core_arithmetic_eq_lem_1596 matrix_exists_lem_288 fun _ _ hM hd => polynomial_rings_prop_lem_82 hM hd

def IsLogLePred84 (g M : ℕ) : ℕ := coreArithmeticDef_2858 g M * (coreArithmeticDef_1120 g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g

theorem log_le_lem_298 (g M : ℕ) : Real.log (coreArithmeticDef_2858 g M * (coreArithmeticDef_1120 g M)! ^ (6 * g) : ℕ) -
    Real.log ((2 * Real.pi) ^ g * √(IsCoreArithmeticLePred416 g M)) ≤ IsLogLePred84 g M := by
  have hA : (1 : ℝ) ≤ (16 * (2 * (g + 1)!) ^ g : ℕ) := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))
  have hb : IsCoreArithmeticLePred416 g M = ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ)⁻¹ := by
    rw [IsCoreArithmeticLePred416, one_div_pow]; push_cast; field_simp
  rw [IsLogLePred84, Nat.cast_add, hb]
  generalize ((16 * (2 * (g + 1)!) ^ g : ℕ) : ℝ) = A at hA
  have h₁ := Real.log_nonneg (one_le_pow₀ (n := g) (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three]))
  have h₂ := Real.log_le_self (zero_le_one.trans hA)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_inv]
  linarith [Real.log_le_self (Nat.cast_nonneg (coreArithmeticDef_2858 g M * (coreArithmeticDef_1120 g M)! ^ (6 * g)))]

theorem core_arithmetic_prop_lem_3574 (S : Neron.WittSubspaceNs1034) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : MatrixLinearNs2836.IsLogHeightDiscrFinrankLePred M₁ C₁)
    {C : ℕ → ℕ → ℕ → ℕ}
    (le : ∀ g n d, schemesCurvesDef_788 M₁ (fun g => coreArithmeticDef_2684 g * coreArithmeticDef_2684 g) C₁ IsLogLePred84 g n d ≤ C g n d) :
    IsFinrankEqPred22 ∧ CoreArithmeticNs1160 C ∧ IsSchemesCurvesExistsPred18 C :=
  matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_13762 S hθ core_arithmetic_eq_lem_22830 (fun g M hM hd =>
    complex_analytic_eq_lem_588 g M hM ((core_arithmetic_eq_lem_22830 g).2 M hM hd).2.2.2.2.1) log_le_lem_298 le

theorem core_arithmetic_le_lem_2248 {H : ℕ → ℕ} (h : CoreArithmeticNs3170 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ) :
    schemesCurvesDef_788 M₁ (fun g => L₁ g * L₂ g * L₃ g * (L₁ g * L₂ g * L₃ g)) (fun g n M d => C₁ (g + n + M + d))
      (fun g M => N g M * (δ g M)! ^ (6 * g) + 16 * (2 * (g + 1)!) ^ g) g n d ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.abelian_heights_le_lem_2 (h.log_le_lem_14 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  unfold schemesCurvesDef_788 artinGaloisDef_1314
  refine h.log_le_lem_14 (i := 199) (h.log_le_lem_14 (i := 198) ?_ (log_card_sum_le_lem_2 h (n := 100) 97 ?_ fun _ _ => ?_)) ?_
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply two hM | apply two hN
    | apply two hδ | apply combinatorics_graph_eq_lem_408 h h₁ | apply combinatorics_graph_eq_lem_408 h h₂ | apply combinatorics_graph_eq_lem_408 h h₃ | apply combinatorics_graph_eq_lem_408 h hC
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62 | beta_reduce

theorem core_arithmetic_eq_lem_8488 (S : MatrixLinearNs2836.WittSubspaceNs1034) (S' : Neron.WittSubspaceNs1034) {M₃ : ℕ → ℕ → ℕ} (hA : MatrixLinearNs2836.IsWittSubspaceEqPred2 M₃)
    (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) :
    IsFinrankEqPred22 ∧ (CoreArithmeticNs1160 fun g n d => ack 28 (g + n + d + 5)) ∧ IsSchemesCurvesExistsPred18 fun g n d => ack 28 (g + n + d + 5) := by
  have hN := core_arithmetic_eq_lem_18994
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (norm_le_of_sum_lem_22 (m := 25) (by omega) _)
  refine core_arithmetic_prop_lem_3574 S' (core_arithmetic_eq_lem_6210 S hA) fun g n d => ?_
  rw [Nat.add_comm _ 5]
  exact (core_arithmetic_le_lem_6598 (m := 26) (by omega) (core_arithmetic_le_lem_2248 (C₁ := fun t => ack 23 (t + 5)) (core_arithmetic_le_lem_4616 (by omega))
    (fun g n => up (core_arithmetic_le_lem_234 hM g n) (by omega)) (fun g M => up ((computable_le_lem_28.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (core_arithmetic_eq_lem_10350 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) core_arithmetic_le_lem_2098 core_arithmetic_eq_lem_15916
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (core_arithmetic_eq_lem_15916 g) (by omega)) (fun t => up le_rfl (by omega)) g n d) (by omega)).trans
      (abs_le_lem_322 27 5 _)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
