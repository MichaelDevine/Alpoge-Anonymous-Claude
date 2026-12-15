module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem convex_measure_prop_lem_1458 (hN : CombinatoricsGraphNs h η β r k₀) {ω : AbelianHeightsNs136} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k)
    (hoff : ∀ j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → ω j k = 0) : ω.ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.prop_fld_2116
  have hη := hN.val_fld_6058
  have h_val_hyp_138 : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, h_val_hyp_138, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_le_hyp_10940 : ¬ j < r := by omega
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    split_ifs <;> simp_all
  · have hb : CoreArithmeticNs130.IsExpLePred24 η k := by
      by_contra hh
      exact coeff_ne_zero_of_val_lem (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have h_lt_hyp_660 : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have core_arithmetic_exists_lem_758 : (0 : ℤ) < k := by exact_mod_cast h_lt_hyp_660
    refine ⟨le_trans hN.prop_fld_1722 core_arithmetic_exists_lem_758.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold logDef_50
    exact Int.lt_ceil.mpr h4

end ArtinDedekindLSeries.CutOutInWeight
