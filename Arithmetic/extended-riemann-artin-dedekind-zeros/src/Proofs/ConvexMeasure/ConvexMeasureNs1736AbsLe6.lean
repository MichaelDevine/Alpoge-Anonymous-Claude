module
public import Proofs.ConvexMeasure.ConvexMeasureNs1030ConvexMeasure270
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs576AbsNeZero
import Proofs.CombinatoricsGraph.ConvexMeasureNs576MatrixAbsNe
import Proofs.ConvexMeasure.ConvexMeasureNs576LogExpLe
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs576ConvexMeasureLePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1736

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

open Classical in
theorem abs_le_lem_6 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    sc.ω.ConvexMeasureNs2124 (1 / 8) fun P => ∀ E : towerBound → ArtinGaloisNs1314 Φ β r → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ •
        zmodDef_6 (P : ℕ) (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)))
          (CoreArithmeticNs32.zmodPrimeZmodDef_4 P sc.n primeDef_168 (fun i => some (primeDef_168 i)) (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))
            (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => ConvexMeasureNs1030.IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240) E)
          (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • CoreArithmeticNs32.primeZmodDef_48 P sc.n (fun φ l => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 (φ, l)).convex_measure_eq_lem_2594 h η) E (some 0)) ≤
      (C * ConvexMeasureNs1482.tendstoDef sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := ConvexMeasureNs576.log_exp_le_lem_18
  obtain ⟨c₁, h₁⟩ := ConvexMeasureNs576.convex_measure_prop_lem_1520
  obtain ⟨c₆, h₆⟩ := ConvexMeasureNs576.convex_measure_eq_zero_lem_836
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 hN h_le_hyp_14146 hst hle hoff
  have h_eq_hyp_1196 := h_le_hyp_14146.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := h_le_hyp_14146.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have h_step_hyp_37780 := h_le_hyp_14146.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨h_mem_hyp_906, h_ne_hyp_194, h_le_hyp_10896⟩ := h₆ hN h_step_hyp_37780 hst hle hoff
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.matrix_linear_eq_lem_1110 (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  obtain ⟨h_poly_hyp_56, -, -, -, -, h_step_hyp_63368, h_sum_hyp_8⟩ := h₄ hN h_eq_hyp_1196 P hP
  obtain ⟨hcard, matrix_linear_exists_lem_288, ℓ, h_step_hyp_16818, hℓ⟩ := ConvexMeasureNs576.zmod_eq_of_prime_card_lem P h_step_hyp_8564
  choose L h_le_hyp_5712 h_ne_zero_hyp_1758 hLc h_step_hyp_8336 using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.prop_fld_2116
  have hη : 0 < η := hN.val_fld_6058
  have hh : 0 < h := hN.h_pos
  have h_step_hyp_27878 : 0 ≤ convexMeasureDef_756 h := by unfold convexMeasureDef_756; positivity
  have h_step_hyp_61820 : ∀ α, (L α).a = Real.toNNReal (convexMeasureDef_756 h) := fun α => by rw [← h_le_hyp_5712 α, Real.toNNReal_coe]
  have hX : zmodDef_6 (P : ℕ) (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)))
        (CoreArithmeticNs32.zmodPrimeZmodDef_4 P sc.n primeDef_168 (fun i => some (primeDef_168 i)) (Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))
          (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => ConvexMeasureNs1030.IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240) E)
        (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (0, 1)) =
      zmodDef_6 (P : ℕ) (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some (primeDef_168 i)))
        (fun v => core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbsZmodPropPred8 (w.sys P h_step_hyp_8564) sc.n ((L b).a • ArtinGaloisNs38.coreArithmeticDef_1914 (convexMeasureDef_68 β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (Node2.IsSubmoduleIffPred (P : ℕ) (some 0)) := by
    rw [ConvexMeasureNs576.convex_measure_eq_of_prime_zmod_lem_8 P h_step_hyp_8564 _ _ _ _ h_mem_hyp_906 hE ℓ hℓ, matrix_linear_exists_lem_288]
    simp only [ConvexMeasureNs576.convex_measure_eq_lem_3400 hr, h_step_hyp_61820, h_ne_zero_hyp_1758, hLc]
  have val_fld_1424 := ConvexMeasureNs576.convex_measure_eq_of_card_zmod_lem (w.sys P h_step_hyp_8564) w.matrix_linear_mem_lem_64 sc.core_arithmetic_le_lem_838 h_step_hyp_8564 h_poly_hyp_56 L hcard ℓ h_step_hyp_16818
    (fun b j μ hμ => h_step_hyp_8336 b j μ hμ) hE (some 0)
  rw [← hX] at val_fld_1424
  simp only [h_step_hyp_61820, h_ne_zero_hyp_1758, hLc, Real.coe_toNNReal _ h_step_hyp_27878] at val_fld_1424
  have hK : (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbsZmodPropPred8 (w.sys P h_step_hyp_8564) sc.n
        (ConvexMeasureNs1488.convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 b).convex_measure_eq_lem_2594 h η) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun b => ConvexMeasureNs1488.convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 b).convex_measure_eq_lem_2594 h η)
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 b j k) h η)) E (some 0) := by
    unfold CoreArithmeticNs32.primeZmodDef_48
    rw [dif_pos h_step_hyp_8564]
  rw [hK] at val_fld_1424
  have val_fld_6084 := ConvexMeasureNs576.combinatorics_graph_prop_of_prime_abs_lem (w := w) P _ (fun φ l => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 (φ, l)).convex_measure_eq_lem_2594 h η)
    h_ne_hyp_194 h_le_hyp_10896 ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => ConvexMeasureNs576.abs_eq_lem_1096 hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹) •
    CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun b => ConvexMeasureNs1488.convexMeasureDef_196 (convexMeasureDef_68 β r) (convexMeasureDef_756 h) ((h_step_hyp_58240 b).convex_measure_eq_lem_2594 h η)
      (AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((ConvexMeasureNs576.convex_measure_le_lem_38 P _ _ _).trans
    (mul_le_mul_of_nonneg_left val_fld_1424 (by positivity))) val_fld_6084).trans ?_
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by unfold convexMeasureDef_756; positivity
  have polynomial_rings_le_lem_24 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [polynomial_rings_le_lem_24]
  have h_card_hyp_8 : Fintype.card (ArtinGaloisNs1314 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (convexMeasureDef_68 β r + 1) := by
    simp [ArtinGaloisNs1314, Fintype.card_prod]
  have h_card_le_hyp_130 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
    rw [h_card_hyp_8]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_6800 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (ArtinGaloisNs1314 Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) := Real.sqrt_nonneg _
  have h_step_hyp_40234 : 0 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have linear_recurrence_eq_lem_486 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤
      ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) *
        Real.sqrt (ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) :=
    mul_le_mul_of_nonneg_right (h_card_le_hyp_130.trans h_le_hyp_6800) hs0
  have linear_recurrence_eq_lem_500 : ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) *
        Real.sqrt (ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤
      Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) * (ConvexMeasureNs1482.tendstoDef sc 1 * (3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_sum_hyp_8 h_step_hyp_40234]
  have linear_recurrence_eq_lem_320 : (3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n)) ≤
      ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  have h_exp_hyp_20 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
  have artin_galois_ne_zero_lem_828 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_step_hyp_8564)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have prop_fld_1712 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
    rw [Real.sqrt_mul prop_fld_1538, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt prop_fld_1712) h_step_hyp_40234
  have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have linear_recurrence_eq_lem_372 := mul_le_mul_of_nonneg_right h_exp_hyp_20 h_step_hyp_40234
  nlinarith [linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, h_step_hyp_40234, artin_galois_ne_zero_lem_828]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1736
