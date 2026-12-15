module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure92
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasure900
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmetic2860

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open AnalyticZeroFree.WittSubspaceNs8

structure ConvexMeasureNs680 (κ : ℕ) (ω : ConvexMeasureNs10) (g : CoreArithmeticNs2422) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  artin_galois_eq_lem_2404 : ConvexMeasureNs2052 ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  prop_fld_920 : 200 ≤ ℓ
  prop_fld_428 : (200 * ℓ) ^ κ ≤ m
  prop_fld_1102 : 10 ≤ κ
  prop_fld_1016 : (m : ℝ) ^ (40 * κ) ≤ S
  log_le_fld_66 : Real.log S ≤ ℓ
  log_le_fld_86 : Real.log G ≤ ℓ
  log_le_fld_20 : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.CoreArithmeticNs198 Y (S ^ κ)⁻¹
  prop_fld_48 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  prop_fld_366 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  prop_fld_36 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  prop_fld_2196 : (S * g.expDef_32 L) ^ κ ≤ g.β
  artin_galois_le_lem_1336 : S ^ κ ≤ k
  prop_fld_1614 : 2 * (m * wd) ≤ k * g.convexMeasureDef_266 L
  prop_fld_1096 : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.expDef_32 L
  prop_fld_940 : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.expDef_32 L * g.convexMeasureDef_266 L
  prop_fld_1894 : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  prop_fld_1486 : g.convexMeasureDef_266 L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  prop_fld_1322 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  ideal_prime_card_le_lem_2 : (m : ℝ) ^ 6 ≤ 2 ^ h
  core_arithmetic_le_lem_2526 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  core_arithmetic_lt_lem_774 : 1 ≤ L

theorem ConvexMeasureNs680.mono {κ κ' : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.prop_fld_1016
  have hpr : (1 : ℝ) ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (by have := g.val_fld_6058; positivity)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.artin_galois_le_lem_1336
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.prop_fld_2196
  have hj1 : (1 : ℝ) ≤ g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_2972 hpr
  have h_step_hyp_41892 : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.prop_fld_1486
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_hyp_41892
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.prop_fld_920]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have h_lt_hyp_2038 : 0 < S ^ κ := by positivity
  have h_step_hyp_14172 := hR.thin
  unfold ConvexMeasureNs10.CoreArithmeticNs198 at h_step_hyp_14172
  refine
    { artin_galois_eq_lem_2404 := hR.artin_galois_eq_lem_2404
      m_ge := hR.m_ge
      prop_fld_920 := hR.prop_fld_920
      prop_fld_428 := (pow_le_pow_right₀ hℓ hκκ').trans hR.prop_fld_428
      prop_fld_1102 := hκ
      prop_fld_1016 := (pow_le_pow_right₀ hm1 (by omega)).trans hR.prop_fld_1016
      log_le_fld_66 := hR.log_le_fld_66
      log_le_fld_86 := hR.log_le_fld_86
      log_le_fld_20 := hR.log_le_fld_20
      thin := ?_
      prop_fld_48 := (pow_le_pow_right₀ hb1 hκκ').trans hR.prop_fld_48
      prop_fld_366 := (pow_le_pow_right₀ hb1 hκκ').trans hR.prop_fld_366
      prop_fld_36 := hR.prop_fld_36
      prop_fld_2196 := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.prop_fld_2196
      artin_galois_le_lem_1336 := hsk.trans hR.artin_galois_le_lem_1336
      prop_fld_1614 := hR.prop_fld_1614
      prop_fld_1096 := hR.prop_fld_1096
      prop_fld_940 := hR.prop_fld_940
      prop_fld_1894 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 hS1) hκκ') (by positivity)).trans
        hR.prop_fld_1894
      prop_fld_1486 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.prop_fld_1486
      top_le := hR.top_le
      prop_fld_1322 := hR.prop_fld_1322
      ideal_prime_card_le_lem_2 := hR.ideal_prime_card_le_lem_2
      core_arithmetic_le_lem_2526 := hR.core_arithmetic_le_lem_2526
      core_arithmetic_lt_lem_774 := hR.core_arithmetic_lt_lem_774 }
  unfold ConvexMeasureNs10.CoreArithmeticNs198
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def ConvexMeasureNs1712 (κ : ℕ) (ω : ConvexMeasureNs10) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def convexMeasureDef_580 (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  convexMeasureDef_444 B * convexMeasureDef_900 (convexMeasureDef_534 m) * r * wd / (2 * B)

def logSumDef_16 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
    CoreArithmeticNs3406.card_exists_lem_2 (convexMeasureDef_92 k (convexMeasureDef_580 m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (combinatorics_graph_le_lem_1572 B) i

end AnalyticZeroFree
