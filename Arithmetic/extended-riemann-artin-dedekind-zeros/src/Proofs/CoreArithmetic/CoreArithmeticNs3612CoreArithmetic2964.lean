module
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CardLePred124
public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.CombinatoricsGraph.CutOutInWeightCombinatoricsGraphLe
public import Proofs.ConvexMeasure.ConvexMeasureNs820ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs580CombinatoricsGraph896
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs826CardIff4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3612

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem core_arithmetic_prop_lem_2964 {P : AbelianHeightsNs136} {m : ℕ} {a b a' b' : ℤ} (hP : P.ConvexMeasureSitesNs2 m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.ConvexMeasureSitesNs2 m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem convex_measure_prop_lem_1180 {P : AbelianHeightsNs136} {m : ℕ} {a b a' b' : ℤ} (hP : P.ConvexMeasureSitesNs2 m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.ConvexMeasureSitesNs2 m a' b' :=
  core_arithmetic_prop_lem_2964 hP fun j k coeff_ne_zero_of_val_lem => ⟨ha.trans (hP.2.2.2 j k coeff_ne_zero_of_val_lem).1, lt_of_lt_of_le (hP.2.2.2 j k coeff_ne_zero_of_val_lem).2 hb⟩

theorem log_exp_le_lem_200 (hη : 0 < η) : TensorLiouvilleNs168.logDef_38 η ≤ logDef_50 η := by
  unfold TensorLiouvilleNs168.logDef_38 logDef_50
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem core_arithmetic_lt_of_exp_lem (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < TensorLiouvilleNs168.logDef_38 η := by
  have h_sqrt_le_hyp_64 : (8 / 5 : ℝ) < 1.8 := by norm_num
  have h_step_hyp_41014 : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 h_step_hyp_41014
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold TensorLiouvilleNs168.logDef_38
  exact Int.lt_ceil.2 h4

theorem core_arithmetic_le_lem_6512 (hη : 0 < η) {k : ℤ} (hk : CoreArithmeticNs130.IsExpLePred24 η k) : 0 ≤ k ∧ k < TensorLiouvilleNs168.logDef_38 η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, core_arithmetic_lt_of_exp_lem hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast core_arithmetic_exists_lem_758.le

theorem core_arithmetic_le_lem_6514 (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ} (hk : IsExpLePred8 h η β k) : 0 ≤ k ∧ k < TensorLiouvilleNs168.logDef_38 η := by
  refine ⟨(CombinatoricsGraphNs682.combinatorics_graph_le_lem_2658 hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hβ' := hN.prop_fld_1198
  have h2 := hk.2
  unfold convexMeasureDef_756 polynomial_rings_eq_lem_5404 at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact core_arithmetic_lt_of_exp_lem hη (le_of_mul_le_mul_left e1 hh)

theorem core_arithmetic_eq_zero_lem_274 (hh : 0 < h) {ω : AbelianHeightsNs136} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : convexMeasureDef_726 h η β r ω l j k = 0 := by
  have hμ : 0 < polynomial_rings_eq_lem_5404 h η k := mul_pos hh (Real.exp_pos _)
  unfold convexMeasureDef_726 convexMeasureDef_896 convexMeasureDef_574
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem core_arithmetic_le_lem_5754 (i j : ℕ) (k : ℤ) : CoreArithmeticNs130.artinGaloisDef_26 r i j k ≤ 1 := by
  unfold CoreArithmeticNs130.artinGaloisDef_26
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem core_arithmetic_eq_lem_14914 {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3612

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem core_arithmetic_prop_lem_2476 (hN : CombinatoricsGraphNs h η β r k₀)
    (hc : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (h_step_hyp_58240 α).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.prop_fld_2116; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · have hs := hc.prop_fld_1368 α j k
    have h0 : (0 : ℝ) ≤ h_step_hyp_58240 α (j + 1) k := (h_step_hyp_58240 α (j + 1) k).2
    have : ((h_step_hyp_58240 α (j + 1) k : ℝ)) ≤ h_step_hyp_58240 α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.prop_fld_376 α j k).trans (ConvexMeasureNs820.convex_measure_le_lem_3310 r η k₀ α.2 j k)
  · exact le_antisymm ((hc.prop_fld_376 α j k).trans_eq ((CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : CoreArithmeticNs130.IsExpLePred24 η k
    · exact CoreArithmeticNs3612.core_arithmetic_le_lem_6512 hN.val_fld_6058 hb
    · exact absurd (hc.prop_fld_1660 α j k hb) coeff_ne_zero_of_val_lem

theorem core_arithmetic_prop_lem_3568 (hN : CombinatoricsGraphNs h η β r k₀) (hω : ∀ α, (h_step_hyp_58240 α).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η)) (x : ArtinGaloisNs1314 Φ β r) :
    (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  have h_step_hyp_7150 := convex_measure_prop_lem_686 hN (CoreArithmeticNs3612.convex_measure_prop_lem_1180 (hω x.1) hN.prop_fld_1722 (CoreArithmeticNs3612.log_exp_le_lem_200 hN.val_fld_6058)) (Fin.is_le x.2)
  refine CoreArithmeticNs3612.core_arithmetic_prop_lem_2964 h_step_hyp_7150 fun j k coeff_ne_zero_of_val_lem => ?_
  by_cases h0 : h_step_hyp_58240 x.1 j k = 0
  · exact absurd (CoreArithmeticNs3612.core_arithmetic_eq_zero_lem_274 hN.h_pos h0) coeff_ne_zero_of_val_lem
  · exact (hω x.1).2.2.2 j k h0

theorem core_arithmetic_prop_lem_2094 {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).ConvexMeasureSitesNs2 m k₁ k₂)
    (x : σ) : (convexMeasureDef_368 θ P x).ConvexMeasureSitesNs2 m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => coeff_ne_zero_of_val_lem ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem core_arithmetic_prop_lem_1776 (hN : CombinatoricsGraphNs h η β r k₀) (x : ArtinGaloisNs1314 Φ β r) :
    (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  have h_step_hyp_7150 := combinatorics_graph_prop_lem_146 (Φ := Φ) hN.h_pos hN.val_fld_6058 hN.val_fld_5168 hN.prop_fld_1198 hN.prop_fld_2116 hN.prop_fld_1722 x
  refine CoreArithmeticNs3612.core_arithmetic_prop_lem_2964 h_step_hyp_7150 fun j k coeff_ne_zero_of_val_lem => ?_
  by_cases hI : IsExpLePred8 h η β k
  · exact CoreArithmeticNs3612.core_arithmetic_le_lem_6514 hN hI
  · exact absurd (show convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold convexMeasureDef_854 CoreArithmeticNs3006
      rw [if_neg hI]) coeff_ne_zero_of_val_lem

theorem core_arithmetic_le_lem_1960 (hN : CombinatoricsGraphNs h η β r k₀) : 1 / 2 ≤ IsNormLtPred4 β r ∧ IsNormLtPred4 β r ≤ 1 := by
  have hβ := hN.val_fld_5168
  have hβ' := hN.prop_fld_1198
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hW : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by
    unfold convexMeasureDef_276
    push_cast
    ring
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_lt_hyp_184 : (0 : ℝ) < 3 * convexMeasureDef_276 β r := by
    rw [hρ]
    linarith
  unfold IsNormLtPred4
  constructor
  · rw [le_div_iff₀ h_lt_hyp_184, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' h_prod_ne_zero_hyp_6]
  · rw [div_le_one h_lt_hyp_184, hρ]
    nlinarith [mul_nonneg hβ.le h_prod_ne_zero_hyp_6]

theorem core_arithmetic_prop_of_sum_lem_12 (hN : CombinatoricsGraphNs h η β r k₀) (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) :
    ∑ x : ArtinGaloisNs1314 Φ β r, AbelianHeightsNs136.wt (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x) η r 0 (TensorLiouvilleNs168.logDef_38 η) =
      (∑ l, (convexMeasureDef_380 β r l : ℝ)) * ∑ α, AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  unfold AbelianHeightsNs136.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [convexMeasureDef_426]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, convex_measure_prop_of_sum_lem_20 hN, ← Finset.sum_mul, mul_assoc]

theorem core_arithmetic_prop_lem_3346 (hN : CombinatoricsGraphNs h η β r k₀)
    (hc : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e) (x : ArtinGaloisNs1314 Φ β r) (j : ℕ) (k : ℤ) :
    convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x j k - (IsNormLtPred4 β r).toNNReal = convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ IsNormLtPred4 β r := le_trans (by norm_num) (core_arithmetic_le_lem_1960 hN).1
  have e := (convex_measure_eq_lem_3204 hN (ω := h_step_hyp_58240 x.1) (i := x.1.2)
    (fun j k => (hc.prop_fld_376 x.1 j k).trans (ConvexMeasureNs820.convex_measure_le_lem_3310 r η k₀ x.1.2 j k))
    (fun j k hk => hc.prop_fld_1416 x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [CoreArithmeticNs3612.core_arithmetic_eq_lem_14914 hθ] at e
  exact e

theorem core_arithmetic_prop_lem_914 (hN : CombinatoricsGraphNs h η β r k₀) (x : ArtinGaloisNs1314 Φ β r) (j : ℕ) (k : ℤ) :
    convexMeasureDef_86 (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (IsNormLtPred4 β r).toNNReal =
      convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ IsNormLtPred4 β r := le_trans (by norm_num) (core_arithmetic_le_lem_1960 hN).1
  have e := (convex_measure_eq_lem_3204 hN (ω := CoreArithmeticNs130.artinGaloisDef_26 r x.1.2) (i := x.1.2) (fun j k => CoreArithmeticNs3612.core_arithmetic_le_lem_5754 _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [CoreArithmeticNs3612.core_arithmetic_eq_lem_14914 hθ] at e
  exact e

theorem core_arithmetic_prop_of_sum_lem_86 (hN : CombinatoricsGraphNs h η β r k₀)
    (hc : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : ArtinGaloisNs1314 Φ β r, AbelianHeightsNs136.wt (convexMeasureDef_368 (IsNormLtPred4 β r).toNNReal (convexMeasureDef_426 (β := β) h η h_step_hyp_58240) x) η r 0 (TensorLiouvilleNs168.logDef_38 η) +
        ∑ x : ArtinGaloisNs1314 Φ β r, AbelianHeightsNs136.wt (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (TensorLiouvilleNs168.logDef_38 η) =
      ∑ x : ArtinGaloisNs1314 Φ β r, AbelianHeightsNs136.wt (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x) η r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold AbelianHeightsNs136.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← core_arithmetic_prop_lem_3346 hN hc x j k]
  congr 1
  have : min (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x j k) (IsNormLtPred4 β r).toNNReal +
      (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x j k - (IsNormLtPred4 β r).toNNReal) = convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem log_eq_lem_92 (hN : CombinatoricsGraphNs h η β r k₀)
    (hc : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 (TensorLiouvilleNs168.logDef_38 η) = AbelianHeightsNs136.wt (h_step_hyp_58240 α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold AbelianHeightsNs136.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (TensorLiouvilleNs168.logDef_38 η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.val_fld_6058.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : h_step_hyp_58240 α j k = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have := (core_arithmetic_prop_lem_2476 hN hc α).2.2.2 j k coeff_ne_zero_of_val_lem
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem convex_measure_le_lem_2490 {P : AbelianHeightsNs136} {m : ℕ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ AbelianHeightsNs136.wt P η m 0 (TensorLiouvilleNs168.logDef_38 η) ∧ AbelianHeightsNs136.wt P η m 0 (TensorLiouvilleNs168.logDef_38 η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact CoreArithmeticNs130.CombinatoricsGraphNs580.combinatorics_graph_le_lem_298 P hP hη (le_of_le_of_eq val_fld_128 (by norm_num)) m

theorem sum_le_lem_1260 (hN : CombinatoricsGraphNs h η β r k₀) : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ convexMeasureDef_68 β r + 1 := by
  have h1 : ∀ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (convexMeasureDef_68 β r - l + r : ℕ) ≤ convexMeasureDef_276 β r := by
      unfold convexMeasureDef_276
      omega
    have hle' : ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) ≤ (convexMeasureDef_276 β r : ℝ≥0) := by exact_mod_cast hle
    have hw : convexMeasureDef_380 β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = convexMeasureDef_68 β r + 1 := by simp

theorem core_arithmetic_prop_lem_2940 {h₀ : ℕ} (hN : CombinatoricsGraphNs h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (convexMeasureDef_68 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      AbelianHeightsNs136.IsCoreArithmeticLtPred22 (fun k => IsCardLePred124 η β r h₀ (l, lv) k - i) := by
  exact CombinatoricsGraphNs826.combinatorics_graph_prop_lem_318 hN φ i l lv

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
