module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1482WittSubspace534
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart3
import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe10
import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart54
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.ConvexMeasureNs170

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2424

theorem convex_measure_eq_lem_1016 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q₀))
    (h₁ : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem convex_measure_eq_lem_4826 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) : w.ArtinGaloisNs1154 ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨diff_on_diff_exists_lem_8, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hq α
  refine ⟨diff_on_diff_exists_lem_8, fun P hP => le_trans ?_ (polynomial_rings_le_of_mvpoly_poly_lem_152 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end ArtinGaloisNs2424

set_option maxHeartbeats 800000 in
theorem CombinatoricsGraphNs232.convex_measure_prop_lem_1140 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h_step_hyp_61772 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (h_lt_hyp_1444 : de ≤ 1 / 10) (h_eq_hyp_4822 : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (matrix_linear_eq_zero_lem_1192 : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ}
    (hH : 0 < coreArithmeticDef_228 ∧ coreArithmeticDef_228 ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ coreArithmeticDef_2504) (hU : 0 < h_mem_hyp_1832 ∧ h_mem_hyp_1832 ≤ lo ∧ h_eq_hyp_106 = 2 * hi)
    (hL : 0 < h_step_hyp_60490 ∧ h_step_hyp_60490 < lL ∧ 2 * lo * (1 / h_step_hyp_60490 - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ = 0 ∧ card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.ArtinGaloisNs1154 ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.ArtinGaloisNs1154 ω S n' (fun _ : Unit => q₀)) (hq : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) (h_le_hyp_9214 : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (h_le_hyp_9472 : (q : ℝ) * S ^ 20 ≤ q₀) (h_le_hyp_11334 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (h_le_hyp_7698 : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (h_ne_zero_hyp_1798 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (h_ne_zero_hyp_174 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (h_le_hyp_1910 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.ConvexMeasureNs74 ω S n (fun _ (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_1950 : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : coreArithmeticDef_228 ≤ coreArithmeticDef_2504 := by nlinarith [hH.2.1, hH.2.2, hN1]
  have h_le_hyp_14004 : h_mem_hyp_1832 ≤ h_eq_hyp_106 := by linarith [hU.2.1, hU.2.2]
  have matrixLinearDef_1192 := fun μ => ConvexMeasureNs1482.core_arithmetic_le_lem_1098 hH.1 hlH μ
  have h_step_hyp_25160 := fun μ => ConvexMeasureNs1482.core_arithmetic_le_lem_1098 hU.1 h_le_hyp_14004 μ
  have contDef_50 := fun μ => ConvexMeasureNs1482.core_arithmetic_le_lem_1098 hL.1 hL.2.1.le μ
  have h_eq_hyp_5248 := log_le_lem_954 hS1 (CombinatoricsGraphNs232.ArtinGaloisNs1154.combinatoricsGraphDef_32 w hq₁)
  have h_le_hyp_504 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have zmodZmodDef_122 := convex_measure_prop_of_measurable_lem_34 (ConvexMeasureNs1482.measurable_le_lem_30 coreArithmeticDef_228 coreArithmeticDef_2504) matrixLinearDef_1192 he (fun i hi μ => (hz i hi μ).1)
  have sU := convex_measure_prop_of_measurable_lem_34 (ConvexMeasureNs1482.measurable_le_lem_30 h_mem_hyp_1832 h_eq_hyp_106) h_step_hyp_25160 he (fun i hi μ => (hz i hi μ).2.1)
  have polynomialRingsDef_94 := convex_measure_prop_of_measurable_lem_34 (ConvexMeasureNs1482.measurable_le_lem_30 h_step_hyp_60490 lL) contDef_50 he (fun i hi μ => (hz i hi μ).2.2)
  have h_step_hyp_30230 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3)) :=
    convex_measure_eq_of_log_lem zmodZmodDef_122 (fun i μ => (convex_measure_le_lem_4164 matrixLinearDef_1192 he _ i μ).trans h_le_hyp_504) hS1 h_eq_hyp_5248
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have h_le_hyp_14532 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_lt_hyp_1290 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_mem_hyp_1054 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have h_le_hyp_4062 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := h_le_hyp_9214
  have h_le_hyp_2892 : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have h_lt_hyp_918 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨h_lt_hyp_918.ne'⟩
  have h_step_hyp_16316 : w.ArtinGaloisNs1154 ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine ArtinGaloisNs2424.convex_measure_eq_lem_1016 w hq₀ hq₁ ?_ ?_ h_lt_hyp_918
    · exact_mod_cast (le_mul_of_one_le_right h_lt_hyp_1290.le h_le_hyp_4048).trans h_le_hyp_2892
    · have := (le_mul_of_one_le_right (by positivity) h_le_hyp_4048).trans h_le_hyp_4062
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h_eq_hyp_1886 : ((CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)]
    exact (CoreArithmeticNs3406.convex_measure_le_lem_4164 le_rfl le_rfl _ _).trans h_le_hyp_504
  have h1 := CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_2 hreg h_step_hyp_30230 hσ hq₁ h_step_hyp_16316 (fun _ => h_le_hyp_4062) h_eq_hyp_1886 hB1 he1 h_ne_zero_hyp_174
  have h_le_hyp_9572 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have h_le_hyp_12420 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have h_le_hyp_11598 : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right h_le_hyp_11598 (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_step_hyp_41820 : (0 : ℝ) < 1 / S := by positivity
  have h_le_hyp_14602 : (0 : ℝ) < S ^ 30 := by positivity
  have h_step_hyp_21120 : ConvexMeasureNs1910 n' (fun i μ => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    convex_measure_eq_of_measurable_mono_lem (a := card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3)) (F := fun x => x - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal) zmodZmodDef_122
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have kappa6 : ∀ i μ, ((card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have h_step_hyp_52246 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    convex_measure_eq_of_log_lem h_step_hyp_21120 (fun i μ => (kappa6 i μ).trans ((convex_measure_le_lem_4164 matrixLinearDef_1192 he _ i μ).trans h_le_hyp_504)) hS1 h_eq_hyp_5248
  have h_eq_hyp_8490 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have h_le_hyp_2024 : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have h_le_hyp_5562 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have h_le_hyp_4994 : 0 ≤ 40 / de * B := by positivity
  have h_le_hyp_1178 : 0 ≤ 40 / de * e₀ := by positivity
  have h_step_hyp_63320 : 40 / S = 40 * (1 / S) := by ring
  have h_step_hyp_6958 : 2 / S = 2 * (1 / S) := by ring
  have h_step_hyp_36720 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := h_le_hyp_11334 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h h_mem_hyp_1054 (by positivity) h_lt_hyp_1290.le
  have h_step_hyp_13896 : ConvexMeasureNs1910 n' (fun i μ => 4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    convex_measure_eq_of_measurable_mono_lem (a := fun i μ => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) h_step_hyp_21120
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have h_step_hyp_16550 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => 4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    convex_measure_eq_of_log_lem h_step_hyp_13896 (fun i μ => by
      have := (kappa6 i μ).trans (convex_measure_le_lem_4164 matrixLinearDef_1192 he _ i μ)
      push_cast
      linarith) hS1 h_eq_hyp_5248
  have h2 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => 4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.smul hreg h_step_hyp_52246 (c := 4) (by norm_num; linarith) h_step_hyp_16550 h_step_hyp_16316 (by linarith) (by linarith)
      (by push_cast; linarith) h_eq_hyp_8490
  have h_step_hyp_12438 : ConvexMeasureNs1910 n' (fun i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    convex_measure_eq_of_measurable_mono_lem (a := fun i μ => 4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) h_step_hyp_13896
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_hyp_5494 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    convex_measure_eq_of_log_lem h_step_hyp_12438 (fun i μ => by
      have h : ((min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_eq_hyp_5248
  have h3 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg h_step_hyp_16550 hσ h_step_hyp_16316 h_step_hyp_36720 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have h_mem_hyp_3278 : 20 / de ≤ S := by
    have h_le_hyp_6678 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left h_le_hyp_6678 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_step_hyp_34004 : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have h_step_hyp_49396 : 20 / de * B = 40 / de * B / 2 := by ring
  have h_step_hyp_11656 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := h_step_hyp_36720 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) h_le_hyp_4048
    linarith
  have h_step_hyp_45506 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3)) :=
    convex_measure_eq_of_log_lem sU (fun i μ => (convex_measure_le_lem_4164 h_step_hyp_25160 he _ i μ).trans h_le_hyp_504) hS1 h_eq_hyp_5248
  have h_step_hyp_4430 : ConvexMeasureNs1910 n' (fun i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) :=
    convex_measure_eq_of_measurable_mono_lem (a := card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_step_hyp_25206 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) :=
    convex_measure_eq_of_log_lem h_step_hyp_4430 (fun i μ => by
      push_cast
      rw [hρ]
      have h := convex_measure_le_lem_4164 h_step_hyp_25160 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_eq_hyp_4822) hS1 h_eq_hyp_5248
  have h_le_hyp_8378 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.smul hreg h_step_hyp_45506 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_mem_hyp_3278) h_step_hyp_25206 hq₁ hB1 he1 (by rw [hρ]; linarith) h_le_hyp_1910
  have h_step_hyp_25248 : ConvexMeasureNs1910 n' (fun i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_measurable_mono_lem (a := fun i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_step_hyp_4430
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_hyp_18434 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_log_lem h_step_hyp_25248 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_eq_hyp_5248
  have h_step_hyp_4640 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg h_step_hyp_25206 hσ hq₁ h_step_hyp_11656 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_le_hyp_8378
  have h_le_hyp_15354 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg h_step_hyp_18434 hσ hq₁ h_step_hyp_16316 (fun _ => h_le_hyp_4062) (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_step_hyp_4640
  have h_step_hyp_41388 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) => card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3)) :=
    convex_measure_eq_of_log_lem polynomialRingsDef_94 (fun i μ => (convex_measure_le_lem_4164 contDef_50 he _ i μ).trans h_le_hyp_504) hS1 h_eq_hyp_5248
  have h_step_hyp_20026 : ConvexMeasureNs1910 n' (fun i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) :=
    convex_measure_eq_of_measurable_mono_lem (a := card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) polynomialRingsDef_94
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_step_hyp_53670 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) :=
    convex_measure_eq_of_log_lem h_step_hyp_20026 (fun i μ => by
      push_cast
      rw [hρ]
      have h := convex_measure_le_lem_4164 contDef_50 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_eq_hyp_4822) hS1 h_eq_hyp_5248
  have val_fld_1586 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.smul hreg h_step_hyp_41388 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_mem_hyp_3278) h_step_hyp_53670 hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have h_step_hyp_49300 : ConvexMeasureNs1910 n' (fun i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_measurable_mono_lem (a := fun i μ => (20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_step_hyp_20026
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_step_hyp_33448 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_log_lem h_step_hyp_49300 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_eq_hyp_5248
  have val_fld_2330 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg h_step_hyp_53670 hσ hq₁ h_step_hyp_11656 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) val_fld_1586
  have val_fld_2546 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg h_step_hyp_33448 hσ hq₁ h_step_hyp_16316 (fun _ => h_le_hyp_4062) (by rw [hρ]; linarith) (by rw [hρ]; linarith) val_fld_2330
  have h_step_hyp_15756 : ∀ i μ, ((min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_hyp_13366 : ∀ i μ, ((min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_hyp_34946 : ∀ i μ, ((min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_step_hyp_7224 : ConvexMeasureNs1910 n' (fun i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) := convex_measure_eq_lem_3072 h_step_hyp_12438 h_step_hyp_25248
  have h_step_hyp_43532 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_log_lem h_step_hyp_7224 (fun i μ => by rw [NNReal.coe_add]; linarith [h_step_hyp_15756 i μ, h_step_hyp_13366 i μ]) hS1 h_eq_hyp_5248
  have h_le_hyp_1604 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.add hreg h_step_hyp_5494 h_step_hyp_18434 h_step_hyp_43532 h_step_hyp_16316 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 h_le_hyp_15354
  have h_step_hyp_44214 : ConvexMeasureNs1910 n' (fun i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) := convex_measure_eq_lem_3072 h_step_hyp_7224 h_step_hyp_49300
  have h_step_hyp_15610 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    convex_measure_eq_of_log_lem h_step_hyp_44214 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [h_step_hyp_15756 i μ, h_step_hyp_13366 i μ, h_step_hyp_34946 i μ])
      hS1 h_eq_hyp_5248
  have h_step_hyp_4110 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.add hreg h_step_hyp_43532 h_step_hyp_33448 h_step_hyp_15610 h_step_hyp_16316 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_le_hyp_1604 val_fld_2546
  have h_eq_hyp_4572 : w.ConvexMeasureNs74 ω S n' (fun _ (_ : Unit) i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_2 hreg h_step_hyp_15610 hσ h_step_hyp_16316 hq₀ (fun _ => h_le_hyp_2892) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_step_hyp_4110
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((card_exists_lem_2 γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)
  have hw : (((CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = ConvexMeasureNs1482.IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ := by
    intro i μ
    rw [ConvexMeasureNs1482.convex_measure_eq_lem_2562 j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, h_sum_lt_hyp_2⟩ := ConvexMeasureNs1482.convex_measure_le_lem_422 j hlo hlh hde h_lt_hyp_1444 he matrix_linear_eq_zero_lem_1192 hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [ConvexMeasureNs1482.core_arithmetic_eq_lem_17920, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ i μ, (((min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [ConvexMeasureNs1482.core_arithmetic_eq_lem_17920] at h
    split_ifs at h <;> linarith
  have artin_galois_le_lem_2234 := convex_measure_eq_of_measurable_mono_lem (a := fun i μ => min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) h_step_hyp_44214
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have h_step_hyp_30232 : ConvexMeasureNs1910 j (fun i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, supp_coeff_le_of_mvpoly_poly_lem_80, hd, -⟩ := artin_galois_le_lem_2234
    exact ⟨hm, supp_coeff_le_of_mvpoly_poly_lem_80, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have h_step_hyp_2880 : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_61772) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (h_eq_hyp_5248 P hP)
  have artin_galois_eq_lem_4852 : ConvexMeasureShapesNs ω S n' (fun _ (_ : Unit) i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    convex_measure_eq_of_log_lem artin_galois_le_lem_2234 (fun i μ => (matrix_det_ne_zero_of_lin_indep_lem_4 i μ).trans hS1) hS1 h_eq_hyp_5248
  have h_step_hyp_26108 : ConvexMeasureShapesNs ω S j (fun _ (_ : Unit) i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    convex_measure_eq_of_log_lem h_step_hyp_30232 (fun i μ => (matrix_det_ne_zero_of_lin_indep_lem_4 i μ).trans hS1) hS1 h_step_hyp_2880
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : w.ConvexMeasureNs74 ω S j (fun _ (_ : Unit) i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    CombinatoricsGraphNs232.ConvexMeasureNs1088.sum_le_lem_4 hreg h_step_hyp_61772 (artin_galois_prop_lem_3100 w (β := β) hS1 hreg.2.1 artin_galois_eq_lem_4852 hq₀ hX) h_step_hyp_26108 (h_eq_hyp_4572 X hX)
  have h_coeff_eq_hyp_48 : w.ConvexMeasureNs74 ω S j (fun _ (_ : Unit) i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg h_step_hyp_26108 hσ (ArtinGaloisNs2424.convex_measure_eq_lem_4826 w h_step_hyp_61772 hq₀) (ArtinGaloisNs2424.convex_measure_eq_lem_4826 w hjn hq) (fun _ => h_le_hyp_9472) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_40440 : ConvexMeasureNs1910 j (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) := convex_measure_lt_lem_360 j lo hi
  have h_step_hyp_38522 : ∀ i μ, ((core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold core_arithmetic_prop_of_matrix_lem
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have h_step_hyp_42210 : ConvexMeasureShapesNs ω S j (fun _ (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) :=
    convex_measure_eq_of_log_lem h_step_hyp_40440 (fun i μ => (h_step_hyp_38522 i μ).trans hS1) hS1 h_step_hyp_2880
  have h_le_hyp_7908 : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.finrankSubmoduleLogDef (P : ℕ) j (fun i μ => (min (4 * (card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i μ - (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (sum_integral_le_of_measurable_prime_lem (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => h_step_hyp_30232.1 i) (fun i => h_step_hyp_40440.1 i)
      (fun i μ => ⟨matrix_det_ne_zero_of_lin_indep_lem_4 i μ, h_step_hyp_38522 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) h_sum_lt_hyp_2)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold core_arithmetic_prop_of_matrix_lem
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have h_eq_hyp_4536 : ((core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = ConvexMeasureNs1482.core_arithmetic_eq_lem_17920 j lo hi i μ := by
        unfold core_arithmetic_prop_of_matrix_lem ConvexMeasureNs1482.core_arithmetic_eq_lem_17920
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, h_eq_hyp_4536]
  intro X hX
  have h_eq_hyp_32 := CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_prop_of_prime_sum_lem h_step_hyp_26108 h_step_hyp_42210 (Real.sqrt_nonneg _) h_le_hyp_7908 (h_coeff_eq_hyp_48 X hX)
  have h_step_hyp_48100 := CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_18 hjn h_step_hyp_42210 h_eq_hyp_32
  refine CombinatoricsGraphNs232.ConvexMeasureNs1088.mono h_step_hyp_48100 ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end AnalyticZeroFree.Field.Quantitative
