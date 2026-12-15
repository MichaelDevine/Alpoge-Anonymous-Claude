module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1734LogExpIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open ConvexMeasureNs556

theorem sqrt_le_lem_162 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : CoreArithmeticNs3364}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) ≤
        Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) ∧
      Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) ≤
        Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) ∧
      PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) ≤ m * Fintype.card σ ∧
      lam * (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) - PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.convex_measure_le_lem_750) hH.matrix_linear_le_lem_810
  have h_lt_hyp_1032 : 0 < η := hH.val_fld_6058
  have val_fld_4140 : 0 < lam := by linarith [hH.convex_measure_le_lem_2478]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.ideal_prime_card_le_lem_2
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.core_arithmetic_le_lem_2526
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.prop_fld_644
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have h_eq_hyp_1574 : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [h_eq_hyp_1574] at h1
    exact h1
  have schemes_curves_mem_lem_272 : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with h_step_hyp_43226
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [h_step_hyp_43226, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg core_arithmetic_exists_lem_758 h_lt_hyp_1032.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have val_fld_2826 : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [h_step_hyp_43226] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 h_lt_hyp_1032.le)).trans hr
  have h_log_eq_hyp_18 : ∀ k : ℤ, (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) val_fld_4140.le)
  have h_ne_zero_hyp_34 : ∀ k : ℤ, (0 : ℝ) ≤ CombinatoricsGraphPairNs.val_exists_lem h η lam k := fun k => (CombinatoricsGraphPairNs.val_exists_lem h η lam k).2
  have h_le_hyp_2932 : ∀ k ∈ S, (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [h_log_eq_hyp_18, div_le_iff₀ val_fld_4140]
    linarith [mul_le_mul_of_nonneg_left (val_fld_2826 k hk) hh.le, hH.convex_measure_le_lem_2478]
  have hlφ : ∀ k : ℤ, lam * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [h_log_eq_hyp_18]; field_simp
  have h_step_hyp_46538 : ∀ α j k, (convexMeasureDef_650 A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [convexMeasureDef_650, convexMeasureDef_692, AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  have h_mem_hyp_3828 : ∀ α j k, k ∉ S → convexMeasureDef_650 A f α j k = 0 := by
    intro α j k hk
    by_contra coeff_ne_zero_of_val_lem
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k coeff_ne_zero_of_val_lem))
  have h_step_hyp_22264 : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := h_mem_hyp_3828 (e.up π) (f (e.lo π) k) k hk
    have h1 : (convexMeasureDef_650 A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [h_step_hyp_46538, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have h_log_sum_mem_hyp_16 : ∀ α j k, k ∉ S → convexMeasureDef_336 e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (h_step_hyp_22264 π k hc.2)
      fin_cases i
      · show convexMeasureDef_336 e h η lam A f (e.up π) j k = 0
        rw [convex_measure_lt_lem_142 e h η lam A f π j k, if_neg hc]
        exact h_mem_hyp_3828 _ j k hk
      · show convexMeasureDef_336 e h η lam A f (e.lo π) j k = 0
        rw [convex_measure_lt_lem_50 e h η lam A f π j k, if_neg hc]
        exact h_mem_hyp_3828 _ j k hk
    · push_neg at hα
      rw [convex_measure_eq_lem_5280 e h η lam A f α hα]
      exact h_mem_hyp_3828 α j k hk
  have hP : PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f α j k : ℝ) ^ 2 := by
    unfold PolynomialRingsNs34.sumDef_196 convexMeasureDef_770
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => sum_mem_lem_580 hh h_lt_hyp_1032 sc.n (convexMeasureDef_650 A f α) S (h_mem_hyp_3828 α)
  have hP' : PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_336 e h η lam A f α j k : ℝ) ^ 2 := by
    unfold PolynomialRingsNs34.sumDef_196 convexMeasureDef_770
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      sum_mem_lem_580 hh h_lt_hyp_1032 sc.n (convexMeasureDef_336 e h η lam A f α) S (h_log_sum_mem_hyp_16 α)
  have h_abs_hyp_36 : ∀ π k j,
      ((convexMeasureDef_650 A f (e.up π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((convexMeasureDef_650 A f (e.lo π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [convex_measure_lt_lem_142 e h η lam A f π j k, convex_measure_lt_lem_50 e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, norm_le_lem_26⟩ := hc
      have hu : (convexMeasureDef_650 A f (e.up π) j k : ℝ) = A := by
        rw [h_step_hyp_46538, if_pos (by omega), mul_one]
      have hl : (convexMeasureDef_650 A f (e.lo π) j k : ℝ) = 0 := by
        rw [h_step_hyp_46538, if_neg (by omega), mul_zero]
      have hφA : CombinatoricsGraphPairNs.val_exists_lem h η lam k ≤ convexMeasureDef_650 A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [h_le_hyp_2932 k (h_step_hyp_22264 π k norm_le_lem_26)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have h_sum_mem_hyp_44 : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.val_le_lem_24 (e.up π) k
      have := hH.combinatorics_graph_le_lem_680
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_336 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_336 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((convexMeasureDef_650 A f (e.up π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((convexMeasureDef_650 A f (e.lo π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((convexMeasureDef_650 A f (e.up π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((convexMeasureDef_650 A f (e.lo π) j k : ℝ) ^ 2 - (convexMeasureDef_336 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => h_abs_hyp_36 π k j, h_sum_mem_hyp_44 π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z IsConvexMeasureExistsPred82
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply IsConvexMeasureExistsPred82
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have h_step_hyp_48496 : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z IsConvexMeasureExistsPred82
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg IsConvexMeasureExistsPred82
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_336 e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [convex_measure_eq_lem_5280 e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f α j k : ℝ) ^ 2 with h_step_hyp_55996
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_336 e h η lam A f α j k : ℝ) ^ 2 with h_step_hyp_14838
  set PolynomialRingsNs1066 := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0) with h_step_hyp_57546
  have h_ne_zero_hyp_604 : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_le_hyp_3740 : 0 ≤ PolynomialRingsNs1066 := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact core_arithmetic_le_lem_6446 (h_ne_zero_hyp_34 k) (by linarith [h_le_hyp_2932 k hk])
    · exact le_refl 0
  have h_step_hyp_61370 : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (h_step_hyp_48496 (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.val_le_lem_24 (e.up π) k
        have := hH.combinatorics_graph_le_lem_680
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (convexMeasureDef_650 A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [h_step_hyp_46538, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_le_hyp_4624 : PolynomialRingsNs1066 ≤ 7 / 16 * Q := by
    calc PolynomialRingsNs1066 ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact matrix_linear_le_lem_1738 hA2 (h_ne_zero_hyp_34 k) (h_le_hyp_2932 k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left h_step_hyp_61370 (by norm_num)
  have h_log_le_hyp_1170 : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (convexMeasureDef_650 A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (convexMeasureDef_650 A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (convexMeasureDef_650 A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [h_step_hyp_46538]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := sum_le_lem_54 (hH.val_le_lem_24 α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_hyp_56302 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => h_log_le_hyp_1170 α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [exp_sum_mem_lem_22 _ (hH.val_le_lem_24 (e.up π)), exp_sum_mem_lem_22 _ (hH.val_le_lem_24 (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.CombinatoricsGraphNs350 π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) - 2 * (CombinatoricsGraphPairNs.val_exists_lem h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have h_step_hyp_16866 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have h_scheme_hyp_12 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact convex_measure_le_of_exp_lem_22 h_lt_hyp_1032 hh (NNReal.coe_nonneg A) hA1 (h_ne_zero_hyp_34 k) (hlφ k) (val_fld_2826 k hk) (Real.exp_pos _) h_step_hyp_16866 h_scheme_hyp_12
    · have hpos := mul_pos (mul_pos hh h_lt_hyp_1032) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) h_lt_hyp_1032)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * PolynomialRingsNs1066 / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [h_step_hyp_57546, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have h_step_hyp_38058 : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h_card_le_hyp_194 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have h_le_hyp_5580 : 0 ≤ h * η := (mul_pos hh h_lt_hyp_1032).le
  have norm_le_lem_26 := convex_measure_le_lem_3984 h_le_hyp_5580 hcard (Nat.cast_nonneg (Fintype.card Pl)) h_card_le_hyp_194
  have h_step_hyp_2524 : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrt_le_lem_176 h_lt_hyp_1032.le h_step_hyp_2524
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_1032.le)
  · exact convex_measure_le_lem_372 h_lt_hyp_1032.le h_step_hyp_56302 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * PolynomialRingsNs1066 / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, h_step_hyp_38058, norm_le_lem_26]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
