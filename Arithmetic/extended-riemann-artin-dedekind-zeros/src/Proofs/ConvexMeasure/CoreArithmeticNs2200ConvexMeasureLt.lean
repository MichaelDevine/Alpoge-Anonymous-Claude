module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace ConvexMeasureNs1430

variable {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem convex_measure_lt_lem_52 (α : σ) (j : ℕ) (c : ℤ) :
    convexMeasureDef_650 A f α j c = if j < f α c then A else 0 := by
  simp only [convexMeasureDef_650, convexMeasureDef_692, AbelianHeightsNs136.IsCoreArithmeticLtPred22]
  split_ifs <;> simp

theorem convex_measure_lt_lem_118 (π : Pl) (j : ℕ) (c : ℤ) :
    convexMeasureDef_336 e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - CombinatoricsGraphPairNs.val_exists_lem h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [convex_measure_lt_lem_52]
  split_ifs <;> simp_all

theorem convex_measure_lt_lem_358 (π : Pl) (j : ℕ) (c : ℤ) :
    convexMeasureDef_336 e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then CombinatoricsGraphPairNs.val_exists_lem h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [convex_measure_lt_lem_52]
  split_ifs <;> simp_all

theorem convex_measure_lt_lem_158 (ι : h_step_hyp_49496) (j : ℕ) (c : ℤ) :
    convexMeasureDef_336 e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8, Equiv.symm_apply_apply]
  exact convex_measure_lt_lem_52 _ _ _

theorem convex_measure_le_lem_318 (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.ideal_prime_card_le_lem_2
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [convex_measure_lt_lem_52, if_pos hc]
  exact hA

theorem combinatorics_graph_le_lem_3150 (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (CombinatoricsGraphPairNs.val_exists_lem h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have hh : 0 < h := lt_of_lt_of_le ht hH.matrix_linear_le_lem_810
  have val_fld_4140 : 0 < lam := by linarith [hH.convex_measure_le_lem_2478]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have matrix_linear_eq_lem_5150 : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.val_fld_6058.le)) hH.ratio
  unfold CombinatoricsGraphPairNs.val_exists_lem
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right val_fld_4140]
  nlinarith

theorem convex_measure_le_lem_602 (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (CombinatoricsGraphPairNs.val_exists_lem h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have hh : 0 < h := lt_of_lt_of_le ht hH.matrix_linear_le_lem_810
  have val_fld_4140 : 0 < lam := by linarith [hH.convex_measure_le_lem_2478]
  have h1 := combinatorics_graph_le_lem_3150 hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ val_fld_4140]
    linarith [hH.convex_measure_le_lem_2478]
  linarith

theorem convex_measure_le_lem_3070 (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    CombinatoricsGraphPairNs.val_exists_lem h η lam c ≤ A ∧ CombinatoricsGraphPairNs.val_exists_lem h η lam c ≤ 1 := by
  have h1 := convex_measure_le_lem_602 hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.ideal_prime_card_le_lem_2
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem convex_measure_le_lem_1584 (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : CombinatoricsGraphPairNs.val_exists_lem h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.convex_measure_le_lem_750
  have hh : 0 < h := lt_of_lt_of_le ht hH.matrix_linear_le_lem_810
  have val_fld_4140 : 0 < lam := by linarith [hH.convex_measure_le_lem_2478]
  have h1 := combinatorics_graph_le_lem_3150 hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right val_fld_4140]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end ConvexMeasureNs1430

theorem convex_measure_prop_lem_1672 {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (convexMeasureDef_336 e h η lam A f α).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.core_arithmetic_le_lem_2526
  have h_ne_zero_hyp_666 : A ≠ 0 := by
    intro h0
    have := hH.ideal_prime_card_le_lem_2
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (convexMeasureDef_336 e h η lam A f (e.up π)).ConvexMeasureSitesNs2 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c coeff_ne_zero_of_val_lem => ?_⟩
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_118, ConvexMeasureNs1430.convex_measure_lt_lem_118]
        have := hH.CombinatoricsGraphNs350 π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_118]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_118]
        have h1 := hH.val_le_lem_24 (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_118] at coeff_ne_zero_of_val_lem
        split_ifs at coeff_ne_zero_of_val_lem with h1 h2
        · exact ConvexMeasureNs1430.convex_measure_le_lem_318 hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [ConvexMeasureNs1430.convex_measure_lt_lem_52, if_pos h2]; exact h_ne_zero_hyp_666)
        · exact absurd rfl coeff_ne_zero_of_val_lem
    · show (convexMeasureDef_336 e h η lam A f (e.lo π)).ConvexMeasureSitesNs2 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c coeff_ne_zero_of_val_lem => ?_⟩
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_358, ConvexMeasureNs1430.convex_measure_lt_lem_358]
        have := hH.CombinatoricsGraphNs350 π c
        have hφA : f (e.lo π) c < f (e.up π) c → CombinatoricsGraphPairNs.val_exists_lem h η lam c ≤ A :=
          fun hc => (ConvexMeasureNs1430.convex_measure_le_lem_3070 hH (ConvexMeasureNs1430.convex_measure_le_lem_318 hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_358]
        split_ifs with h1
        · exact (ConvexMeasureNs1430.convex_measure_le_lem_3070 hH (ConvexMeasureNs1430.convex_measure_le_lem_318 hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_358]
        have h1 := hH.val_le_lem_24 (e.up π) c
        have h2 := (hH.CombinatoricsGraphNs350 π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ConvexMeasureNs1430.convex_measure_lt_lem_358] at coeff_ne_zero_of_val_lem
        split_ifs at coeff_ne_zero_of_val_lem with h1 h2
        · exact ConvexMeasureNs1430.convex_measure_le_lem_318 hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [ConvexMeasureNs1430.convex_measure_lt_lem_52, if_pos h2]; exact h_ne_zero_hyp_666)
        · exact absurd rfl coeff_ne_zero_of_val_lem
  · have coreArithmeticDef_2274 : convexMeasureDef_336 e h η lam A f (e (Sum.inr ι)) = convexMeasureDef_650 A f (e (Sum.inr ι)) := by
      funext j c
      rw [ConvexMeasureNs1430.convex_measure_lt_lem_158, ConvexMeasureNs1430.convex_measure_lt_lem_52]
    rw [coreArithmeticDef_2274]
    exact hH.ok _

theorem convex_measure_eq_lem_5022 {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    convexMeasureDef_368 (A - 2 * θ) (convexMeasureDef_176 θ (convexMeasureDef_336 e h η lam A f)) = convexMeasureDef_650 (A - 2 * θ) f := by
  have h_step_hyp_16452 : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left h_step_hyp_16452 A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [convexMeasureDef_368, convexMeasureDef_176]
  rw [ConvexMeasureNs1430.convex_measure_lt_lem_52]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (convexMeasureDef_336 e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [ConvexMeasureNs1430.convex_measure_lt_lem_118]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := ConvexMeasureNs1430.convex_measure_le_lem_1584 hH (ConvexMeasureNs1430.convex_measure_le_lem_318 hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : CombinatoricsGraphPairNs.val_exists_lem h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (convexMeasureDef_336 e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [ConvexMeasureNs1430.convex_measure_lt_lem_358]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := ConvexMeasureNs1430.convex_measure_le_lem_1584 hH (ConvexMeasureNs1430.convex_measure_le_lem_318 hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [ConvexMeasureNs1430.convex_measure_lt_lem_158]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end ArtinDedekindLSeries.CoreArithmeticNs2200

