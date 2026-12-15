module

public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisMemPart2
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs748LogLe1606
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisMem
public import Proofs.ArtinGalois.CoreArithmeticNs3330AbsLe1370
public import Proofs.ArtinGalois.CoreArithmeticNs3330LogSqrtLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3330LogLe242
public import Proofs.CoreArithmetic.CoreArithmeticNs3330CoreArithmetic3120
public import Proofs.CoreArithmetic.CoreArithmeticNs3330ExpLe316
public import Proofs.ConvexMeasure.FieldIntegrableLe2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1986 : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 →
    ∀ (p : CoreArithmeticNs226 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).1) ≤ o ∧ norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).2) ≤ o) →
      (∀ i, norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ ρ / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → artinGaloisDef_1328 ≤ Real.exp E →
      ∃ U : ConvexMeasureNs30 h p ℓ A ρ o, U.s.mvpolyPolySuppDef ≤ Real.exp (E ^ c₀ * c₀) ∧ U.CoreArithmeticNs190 (c₀ * artinGaloisDef_1328 * ρ ^ 2 * o) := by
  classical
  obtain ⟨ArtinGaloisNs674, val_fld_1540, hbc⟩ := CoreArithmeticNs3330.log_le_lem_1632 (L := L)
  obtain ⟨c, hc, h_card_hyp_132⟩ := CoreArithmeticNs3330.convex_measure_le_lem_1102 152 (10 ^ 30 * ArtinGaloisNs674) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h artinGaloisDef_1328 m0 hL p ι _ ℓ A R B ρ o E hA hρ ho h_le_hyp_4350 log_height_finrank_le_lem_62 hpr hℓ hE hι hR hB h_step_hyp_7626 h_step_hyp_31890 h_step_hyp_33364 h_step_hyp_26276
  obtain ⟨K, hK, h_step_hyp_6242⟩ := h_card_hyp_132 E hE
  set G : ℝ := Real.exp E with h_step_hyp_17858
  have val_fld_4214 : 7 ≤ G := CoreArithmeticNs3330.exp_le_lem_316 hE
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have prop_fld_2202 : 100 ≤ artinGaloisDef_1328 := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_le_hyp_10586 : G⁻¹ ≤ o := (inv_le_comm₀ ho h_ne_zero_hyp_1506).mp h_step_hyp_33364
  have h_le_hyp_5268 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have h_lt_hyp_86 : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ val_fld_2938; linarith
  set MatrixLinearNs2280 : ℝ := 2 * K * r' with h_log_supp_eq_hyp
  set h_step_hyp_59176 : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.galoisLogCardDef p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_le_hyp_2202 : 0 ≤ MatrixLinearNs2280 := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * MatrixLinearNs2280 := le_add_of_nonneg_right (mul_nonneg hw0 h_le_hyp_2202)
  set δ : ℝ := h_step_hyp_59176 / (1 + w * MatrixLinearNs2280) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have h_lt_hyp_1050 : 0 < h_step_hyp_59176 := inv_pos.mpr (mul_pos (by positivity) (pow_pos h_ne_zero_hyp_1506 80))
  have h_lt_hyp_178 : 0 < δ := div_pos h_lt_hyp_1050 (by linarith)
  have h_le_hyp_9526 : δ ≤ h_step_hyp_59176 := div_le_self h_lt_hyp_1050.le hden
  obtain ⟨h_le_hyp_5262, h_mem_hyp_1908, h_step_hyp_47216, h_le_hyp_5372, h_le_hyp_14106, -⟩ :=
    CoreArithmeticNs3330.core_arithmetic_eq_lem_25684 (K := K) val_fld_4214 hA' h_step_hyp_7626 hδ1 h_lt_hyp_178.le h_le_hyp_9526 hκ
  have h_step_hyp_14932 : δ ≤ o := h_le_hyp_9526.trans (h_le_hyp_5372.trans h_le_hyp_10586)
  have h_le_hyp_13390 : δ ≤ 1 := h_le_hyp_9526.trans h_le_hyp_14106
  set R₁ : ℝ := max R 1 with h_step_hyp_50752
  set IsAbsLtPred38 : ℝ := max B 0 with h_eq_hyp_7758
  set R' : ℝ := artinGaloisDef_1328 * R₁ with h_step_hyp_42748
  set h_poly_hyp_20 : ℝ := IsAbsLtPred38 + R' * Real.log (2 * R' * (1 + w * MatrixLinearNs2280) / h_step_hyp_59176) with h_mvpoly_poly_ne_zero_hyp
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * R' * (1 + w * MatrixLinearNs2280) / h_step_hyp_59176) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_lt_hyp_1050]
    have h2 : 1 ≤ 2 * R' * (1 + w * MatrixLinearNs2280) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have h_le_hyp_54 : 0 ≤ h_poly_hyp_20 := by
    have : 0 ≤ IsAbsLtPred38 := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) h_log_le_hyp_998)
  obtain ⟨val_fld_2370, I₀, θ, h_ne_zero_hyp_2022, h_lt_hyp_2, h_eq_hyp_26, sumDef_588⟩ : ∃ (val_fld_2370 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset CombinatoricsGraphNs16) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * artinGaloisDef_1328 * o ∧ ∀ i,
        (ConvexMeasureConeNs26 I₀ (val_fld_2370 i).1 ∧ ConvexMeasureConeNs26 I₀ (val_fld_2370 i).2) ∧
        (h.IsRat (val_fld_2370 i).1 R' h_poly_hyp_20 ∧ h.IsRat (val_fld_2370 i).2 R' h_poly_hyp_20) ∧
        (o + dist (val_fld_2370 i).1 (ℓ i).1 ≤ θ ∧ o + dist (val_fld_2370 i).2 (ℓ i).2 ≤ θ) ∧
        (norm_integral_eq_of_measurable_lem (val_fld_2370 i).1 ≤ ρ ∧ norm_integral_eq_of_measurable_lem (val_fld_2370 i).2 ≤ ρ) ∧
        (norm_integral_eq_of_measurable_lem (absDef_564 (val_fld_2370 i).1) ≤ δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 (val_fld_2370 i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, norm_integral_eq_of_measurable_lem x ≤ dist x y + norm_integral_eq_of_measurable_lem y := fun x y => dist_triangle x y 0
    have matrix_linear_eq_lem_10524 : 100 * o ≤ artinGaloisDef_1328 * o := mul_le_mul_of_nonneg_right prop_fld_2202 ho.le
    by_cases h_step_hyp_58940 : 2 * (artinGaloisDef_1328 + 2) * o ≤ ρ
    · obtain ⟨val_fld_2370, I₀, hrec⟩ := artin_galois_exists_lem_836 hL ℓ (R := R₁) (B := IsAbsLtPred38) (o := o) hR₁ h_lt_hyp_178 h_le_hyp_13390
        (fun i => ⟨(log_height_finrank_le_lem_62 i).1.mono (le_max_left _ _) (le_max_left _ _),
          (log_height_finrank_le_lem_62 i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have diff_on_diff_exists_lem_8 : artinGaloisDef_1328 * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * MatrixLinearNs2280) / h_step_hyp_59176) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) h_lt_hyp_178)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ h_lt_hyp_1050.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨val_fld_2370, I₀, (artinGaloisDef_1328 + 2) * o, mul_pos (by linarith only [prop_fld_2202]) ho, by linarith only [h_step_hyp_58940, matrix_linear_eq_lem_10524, ho],
        by linarith only [matrix_linear_eq_lem_10524, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, norm_le_lem_480⟩, ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : IsAbsLtPred38 + artinGaloisDef_1328 * R₁ * Real.log (2 * R₁ / δ) ≤ h_poly_hyp_20 := by rw [h_mvpoly_poly_ne_zero_hyp]; linarith only [diff_on_diff_exists_lem_8]
      have h_eq_hyp_1778 : artinGaloisDef_1328 * R₁ ≤ R' := le_of_eq h_step_hyp_42748.symm
      refine ⟨hlv, ⟨hr1.mono h_eq_hyp_1778 hB1, norm_le_lem_480.mono h_eq_hyp_1778 hB1⟩,
        ⟨by linarith only [core_arithmetic_eq_lem_3242, h_step_hyp_14932], by linarith only [has_deriv_eq_lem_62, h_step_hyp_14932]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (val_fld_2370 i).1 (ℓ i).1
        linarith only [this, core_arithmetic_eq_lem_3242, (hℓ i).1, h_step_hyp_14932, h_step_hyp_58940, ho, matrix_linear_eq_lem_10524]
      · have := hn (val_fld_2370 i).2 (ℓ i).2
        linarith only [this, has_deriv_eq_lem_62, (hℓ i).2, h_step_hyp_14932, h_step_hyp_58940, ho, matrix_linear_eq_lem_10524]
    · push_neg at h_step_hyp_58940
      have h0 : h.IsRat (0 : h.W.M.F) R' h_poly_hyp_20 := Ext.IsRat.mvpoly_poly_eq_lem_20.mono (by linarith only [hR']) h_le_hyp_54
      have h_ne_zero_hyp_608 : ConvexMeasureConeNs26 (∅ : Finset CombinatoricsGraphNs16) (0 : h.W.M.F) := fun g _ _ _ => h.W.convex_measure_eq_zero_lem_490 g
      have h_step_hyp_23720 : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [h_le_hyp_5268, hρ]
        linarith only [this, h_le_hyp_4350]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [h_step_hyp_23720],
        by linarith only [h_step_hyp_58940, matrix_linear_eq_lem_10524, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = norm_integral_eq_of_measurable_lem y := fun y => dist_comm 0 y
      refine ⟨⟨h_ne_zero_hyp_608, h_ne_zero_hyp_608⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [convex_measure_iff_lem_362]; linarith only [hρ]
      · simp only [convex_measure_iff_lem_362]; linarith only [hρ]
      · rw [CoreArithmeticNs3330.artin_galois_eq_zero_lem_524]; exact h_lt_hyp_178.le
      · rw [CoreArithmeticNs3330.artin_galois_eq_zero_lem_524]; exact h_lt_hyp_178.le
  have h_eq_hyp_6940 := fun i => (sumDef_588 i).1
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem := fun i => (sumDef_588 i).2.1
  have h_step_hyp_47996 := fun i => (sumDef_588 i).2.2.1
  have hnm := fun i => (sumDef_588 i).2.2.2.1
  have hp0 := fun i => (sumDef_588 i).2.2.2.2
  set φ := (injDef_80 h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (injDef_80 h.toExt).spec I₀
  have hφ1 : ∀ i, φ (val_fld_2370 i).1 = g • (val_fld_2370 i).1 := fun i => hg _ (h_eq_hyp_6940 i).1
  have hφ2 : ∀ i, φ (val_fld_2370 i).2 = g • (val_fld_2370 i).2 := fun i => hg _ (h_eq_hyp_6940 i).2
  have hgn : ∀ x : h.W.M.F, norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.convex_measure_eq_zero_lem_490 g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, IsCardLePred12 (φ (val_fld_2370 i).1) := fun i => by rw [hφ1]; exact ((log_height_finrank_eq_zero_of_mvpoly_poly_lem i).1.matrix_linear_eq_lem_120 g).mean
  have norm_le_lem_26 : ∀ i, IsCardLePred12 (φ (val_fld_2370 i).2) := fun i => by rw [hφ2]; exact ((log_height_finrank_eq_zero_of_mvpoly_poly_lem i).2.matrix_linear_eq_lem_120 g).mean
  have hn1 : ∀ i, norm_integral_eq_of_measurable_lem (φ (val_fld_2370 i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, norm_integral_eq_of_measurable_lem (φ (val_fld_2370 i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, IsCoreArithmeticExistsPred342 (A • φ (val_fld_2370 i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((log_height_finrank_eq_zero_of_mvpoly_poly_lem i).2.matrix_linear_eq_lem_120 g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (val_fld_2370 i).1) ∪
    (Finset.univ.image fun i => A • φ (val_fld_2370 i).2) ∪ {0} with h_step_hyp_54166
  set CoreArithmeticInjNs2 : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (val_fld_2370 i).1, A • φ (val_fld_2370 i).2)) ∪
      (Finset.univ.image fun i => (φ (val_fld_2370 i).1, (0 : h.W.M.F))) with h_step_hyp_11188
  have h_step_hyp_44930 : ∀ y ∈ Y, (∃ i, y = φ (val_fld_2370 i).1) ∨ (∃ i, y = A • φ (val_fld_2370 i).2) ∨ y = 0 := by
    intro y hy
    rw [h_step_hyp_54166] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have h_mem_hyp_1020 : ∀ q ∈ CoreArithmeticInjNs2, ∃ i, q = (φ (val_fld_2370 i).1, A • φ (val_fld_2370 i).2) ∨ q = (φ (val_fld_2370 i).1, 0) := by
    intro q hq
    rw [h_step_hyp_11188] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have h_le_hyp_11368 : ∀ i, φ (val_fld_2370 i).1 ∈ Y := fun i => by
    rw [h_step_hyp_54166]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (val_fld_2370 i).1) (Finset.mem_univ i)))
  have h_mem_hyp_2592 : ∀ i, A • φ (val_fld_2370 i).2 ∈ Y := fun i => by
    rw [h_step_hyp_54166]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (val_fld_2370 i).2) (Finset.mem_univ i)))
  have h_mem_hyp_2608 : (0 : h.W.M.F) ∈ Y := by
    rw [h_step_hyp_54166]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (val_fld_2370 i).1, A • φ (val_fld_2370 i).2) ∈ CoreArithmeticInjNs2 := fun i => by
    rw [h_step_hyp_11188]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (val_fld_2370 i).1, A • φ (val_fld_2370 i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (val_fld_2370 i).1, (0 : h.W.M.F)) ∈ CoreArithmeticInjNs2 := fun i => by
    rw [h_step_hyp_11188]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (val_fld_2370 i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have h_exists_hyp_348 : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [h_step_hyp_54166]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, val_fld_2938]
  have hPc : (CoreArithmeticInjNs2.card : ℝ) ≤ 4 * G := by
    have h1 : CoreArithmeticInjNs2.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [h_step_hyp_11188]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (CoreArithmeticInjNs2.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, val_fld_2938]
  have h_step_hyp_40434 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_le_hyp_9232 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul h_step_hyp_7626 h_step_hyp_31890 (by linarith only [hρ]) h_ne_zero_hyp_1506.le
  have h_step_hyp_48024 : IsComputableExistsPred12 Y CoreArithmeticInjNs2 (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases h_step_hyp_44930 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, h_step_hyp_31890, h_step_hyp_40434, h_ne_zero_hyp_1506]⟩
      · refine ⟨CoreArithmeticNs3676.core_arithmetic_le_lem_5044 (norm_le_lem_26 i) A, ?_⟩
        rw [convex_measure_eq_lem_6884]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, h_le_hyp_9232, h_step_hyp_40434, h_ne_zero_hyp_1506]
      · exact ⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, by rw [convex_measure_iff_lem_362]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := h_mem_hyp_1020 q hq
      · exact ⟨h_le_hyp_11368 i, h_mem_hyp_2592 i, hb2 i⟩
      · exact ⟨h_le_hyp_11368 i, h_mem_hyp_2608, ⟨0, (Ext.IsRat.mvpoly_poly_eq_lem_20 (h := h.toExt)).range⟩⟩
  have hadm : IsAbsLePred120 Y r' κ (IsAbsExistsPred58 h.toExt r') := by
    intro z hz
    obtain ⟨deriv_card_coeff_prop_lem, hzb, h_mem_hyp_3560, J, matrix_eq_zero_lem_168, hzJ⟩ := hz
    refine ⟨deriv_card_coeff_prop_lem, hzb, h_mem_hyp_3560, fun y hy => ?_⟩
    have h_step_hyp_21172 : 0 ≤ norm_integral_eq_of_measurable_lem z := convex_measure_eq_zero_lem_728 z
    have hip : ∀ x : h.W.M.F, ConvexMeasureConeNs26 I₀ x → norm_integral_eq_of_measurable_lem (absDef_564 x) ≤ δ → |tensorLiouvilleDef_126 (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (CoreArithmeticNs3330.abs_le_lem_1370 h.toExt hx matrix_eq_zero_lem_168 hzJ).trans
        (mul_le_mul hpx h_mem_hyp_3560 h_step_hyp_21172 h_lt_hyp_178.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h_lt_hyp_178.le (by linarith only [h_lt_hyp_86])) hA'
    rcases h_step_hyp_44930 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (h_eq_hyp_6940 i).1 (hp0 i).1).trans hκ'
    · rw [convex_measure_eq_lem_1146, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (h_eq_hyp_6940 i).2 (hp0 i).2) A.coe_nonneg
    · rw [convex_measure_eq_zero_lem_578, abs_zero]; exact h_le_hyp_5262
  set H₀ : ℝ := 10 ^ 4 * ArtinGaloisNs674 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_step_hyp_334
  set H : ℝ := 10 ^ 4 * ArtinGaloisNs674 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_step_hyp_47006
  have val_fld_5594 : 0 ≤ 10 ^ 4 * ArtinGaloisNs674 := mul_nonneg (by norm_num) (by linarith only [val_fld_1540])
  have h_le_hyp_5242 : 0 ≤ H₀ := mul_nonneg (mul_nonneg val_fld_5594 (pow_nonneg h_ne_zero_hyp_1506.le 6)) (sq_nonneg _)
  have h_le_hyp_2568 : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_2938 (by norm_num)) val_fld_5594)
      (sq_nonneg _)
  have h_ne_zero_hyp_280 : 0 ≤ H := h_le_hyp_5242.trans h_le_hyp_2568
  have h_le_hyp_2816 : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [h_step_hyp_334, h_step_hyp_47006]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right h_step_hyp_7626 h_le_hyp_5242
  have h_le_hyp_1264 : R' ≤ G ^ 2 := by
    rw [h_step_hyp_42748, pow_two]; exact mul_le_mul h_step_hyp_26276 (max_le hR val_fld_2938) (by linarith only [hR₁]) h_ne_zero_hyp_1506.le
  have h_le_hyp_3636 : (0 : ℝ) ≤ IsAbsLtPred38 := le_max_right B 0
  have h_le_hyp_7678 : IsAbsLtPred38 ≤ G := max_le hB h_ne_zero_hyp_1506.le
  have h_eq_hyp_1580 : ∀ s : MatrixLinearStateNs h p, s.mvpolyPolySuppDef ≤ MatrixLinearNs2280 → ∀ x : h.W.M.F, h.IsRat x R' h_poly_hyp_20 → norm_integral_eq_of_measurable_lem (absDef_564 x) ≤ δ →
      (h.norm_iff_lem p).b (φ x) s.IsConvexMeasureExistsPred2 ≤ H₀ := by
    intro s hs x hx hpx
    have h_step_hyp_2054 : norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + w * MatrixLinearNs2280) ≤ h_step_hyp_59176 := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h artinGaloisDef_1328 m0 hL p s x R' IsAbsLtPred38 MatrixLinearNs2280 h_step_hyp_59176 hR' h_lt_hyp_1050 h_le_hyp_14106 hs hx h_step_hyp_2054
    rw [max_eq_left h_le_hyp_3636] at h1
    exact h1.trans (CoreArithmeticNs3330.log_le_of_exp_lem_20 h_step_hyp_17858.symm hE val_fld_1540 (by linarith only [prop_fld_2202]) h_step_hyp_26276 hR' h_le_hyp_1264 h_le_hyp_3636 h_le_hyp_7678)
  have h_ne_zero_hyp_844 : 0 ≤ r' := by linarith only [h_lt_hyp_86]
  have hbound : ∀ n ∈ (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).coreArithmeticDef_120 (IsAbsExistsPred58 h.toExt r') Chain2.o (2 * K),
      ∀ y ∈ Y, (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, polynomial_rings_eq_lem_5442, -⟩ := MatrixLinearStateNs.artin_galois_le_lem_404 h_ne_zero_hyp_844 (fun z hz => hz) hn
    subst hsn
    have hsL : s.mvpolyPolySuppDef ≤ MatrixLinearNs2280 := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at polynomial_rings_eq_lem_5442; exact polynomial_rings_eq_lem_5442
    have hvol : s.IsConvexMeasureExistsPred2 ∈ absDef_84 (h.core_arithmetic_eq_lem_17920 p) := s.artin_galois_mem_lem_414.1
    show (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.b y s.IsConvexMeasureExistsPred2 ≤ H
    rcases h_step_hyp_44930 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (h_eq_hyp_1580 s hsL _ (log_height_finrank_eq_zero_of_mvpoly_poly_lem i).1 (hp0 i).1).trans h_le_hyp_2568
    · rw [core_arithmetic_eq_lem_1544 hvol A (norm_le_lem_26 i)]
      exact (mul_le_mul_of_nonneg_left (h_eq_hyp_1580 s hsL _ (log_height_finrank_eq_zero_of_mvpoly_poly_lem i).2 (hp0 i).2) A.coe_nonneg).trans h_le_hyp_2816
    · rw [core_arithmetic_eq_zero_lem_76 hvol]; exact h_ne_zero_hyp_280
  have polynomial_rings_eq_lem_496 : ∀ y ∈ Y, (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).b y Chain2.o = 0 :=
    fun y _ => Place.convex_measure_eq_zero_lem_268 (v := (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem) y
  obtain ⟨h_step_hyp_61424, h_step_hyp_48944⟩ := CoreArithmeticNs3330.log_le_lem_1064 (K := K) val_fld_4214 val_fld_1540 h_step_hyp_47006
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_step_hyp_61424 h_step_hyp_48944 (by norm_num)) (by norm_num)).trans hK
  have hK1 := CoreArithmeticNs3330.core_arithmetic_le_lem_2416 h_step_hyp_61424 h_le_hyp_5262 h_mem_hyp_1908 hK2
  have val_fld_4718 : 1 ≤ G ^ 2 := one_le_pow₀ val_fld_2938
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_ne_zero_hyp_1506 3))
  have prop_fld_734 : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) val_fld_2938
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_ne_zero_hyp_1506 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := CoreArithmeticNs3676.core_arithmetic_prop_of_card_lem_26 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) Chain2.o Y CoreArithmeticInjNs2
    (IsAbsExistsPred58 h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    artin_galois_mem_lem_734 h_step_hyp_48024 h_exists_hyp_348 hPc hadm hbound polynomial_rings_eq_lem_496 (by linarith only [val_fld_2938]) (by linarith only [val_fld_4718])
    h_lt_hyp_86 h_ne_zero_hyp_280 hε0 prop_fld_734 he0 (CoreArithmeticNs3330.tot_deg_le_lem_36 val_fld_4214) h_le_hyp_5262 hK1 hK2
  obtain ⟨s, h_sum_mem_hyp_46, -, polynomial_rings_eq_lem_5442, -⟩ := MatrixLinearStateNs.artin_galois_le_lem_404 h_ne_zero_hyp_844 (fun z hz => hz) hΛ
  have hsL : s.mvpolyPolySuppDef ≤ MatrixLinearNs2280 := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at polynomial_rings_eq_lem_5442; exact polynomial_rings_eq_lem_5442
  have h_step_hyp_16452 : ρ + θ ≤ 2 * G := by linarith only [h_lt_hyp_2, h_step_hyp_31890]
  have h_le_hyp_13332 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  refine ⟨{
      val_fld_2370 := val_fld_2370, I₀ := I₀, abs_eq_zero_fld := h_eq_hyp_6940, θ := θ, val_fld_6056 := h_ne_zero_hyp_2022, sum_ne_zero_of_abs_lem := h_step_hyp_47996, norm_le := hnm,
      s := s, Y := Y, CoreArithmeticInjNs2 := CoreArithmeticInjNs2, mem := fun i => ⟨h_le_hyp_11368 i, h_mem_hyp_2592 i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, IsCoreArithmeticMemPred22 := h_step_hyp_48024, adm := hadm,
      schemes_curves_eq_lem_248 := by rw [h_sum_mem_hyp_46]; exact hst, prop_fld_2326 := h_le_hyp_5262, tot_deg_le_lem_36 := ?_, convex_measure_le_lem_750 := ?_, matrix_linear_le_lem_810 := ?_,
      ideal_prime_card_le_lem_2 := hA, core_arithmetic_le_lem_2526 := ?_, one_le := h_lt_hyp_86
    }, ?_, ?_⟩
  · refine h_step_hyp_47216.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) val_fld_2938
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos h_ne_zero_hyp_1506 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left h_step_hyp_16452 (pow_nonneg h_ne_zero_hyp_1506.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_ne_zero_hyp_1506.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul h_step_hyp_7626 h_step_hyp_16452 (by linarith only [h_ne_zero_hyp_2022, hρ]) h_ne_zero_hyp_1506.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_ne_zero_hyp_1506.le 7
    rw [hr']; linarith only [h1, h2, h_le_hyp_13332, h3]
  · exact CoreArithmeticNs3330.witt_subspace_le_lem_564 h_step_hyp_17858.symm hE val_fld_1540 hc (le_max_left _ _) hsL h_step_hyp_6242
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := CoreArithmeticNs3330.core_arithmetic_prop_lem_3120 (c := max c 300) val_fld_4214 hA' h_step_hyp_7626 hρ h_step_hyp_31890 ho h_le_hyp_10586 h_le_hyp_4350
      prop_fld_2202 h_ne_zero_hyp_2022 h_lt_hyp_2 h_eq_hyp_26 he0.le h_le_hyp_5262 h_step_hyp_47216 (le_max_right _ _)
    exact ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩

end ArtinDedekindLSeries.ArtinGaloisNs748
