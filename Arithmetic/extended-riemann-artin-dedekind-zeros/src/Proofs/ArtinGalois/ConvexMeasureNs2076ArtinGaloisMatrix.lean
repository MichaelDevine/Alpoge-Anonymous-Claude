module

public import Proofs.ArtinGalois.MatrixLinearNs2048LogSumLePart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisMatrix
public import Proofs.ArtinGalois.FieldWittSubspaceEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1358

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_prop_of_matrix_det_lem_24 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.ArtinGaloisNs846 ω)
    (hc : w.artinGaloisDef_1328 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {Hn CoreArithmeticNs1650 : ℕ}
    (hH : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (diff_on_diff_exists_lem_8 : Real.log Hn ≤ S)
    (s₀ : 𝓞 L) (hs₀ : NumberField.house ((s₀ : 𝓞 L) : L) ≤ CoreArithmeticNs1650) (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * s₀ + submoduleZmodDef_2 v 0 1 ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (h_eq_hyp_9254 : ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.IsLogSumExistsPred8 w.toConvexMeasureReductionNs k Hn CoreArithmeticNs1650 C)
    {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hR : 0 ≤ R)
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + C * ∑ v, (norm_integral_eq_of_measurable_lem (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3))) ∧
      ω.ConvexMeasureNs2124 δ fun P => ∀ hP : P ∈ w.IsMultiplicativeSpectrumPoint, ∀ nd : Fin k → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
        (∀ v, w.ι P hP (submoduleZmodDef_2 v 0 0) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + w.ι P hP (submoduleZmodDef_2 v 0 1) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0) →
        ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd → (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * w.ι P hP s₀ →
        ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
          dist (w.zmodZmodDef P x) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
  classical
  have h_sum_hyp_258 : mass_2 (w.W.M.Sub Unit) = 1 := CoreArithmeticNs24.convex_measure_eq_lem_1214 w.W
  have h_step_hyp_40126 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have h_step_hyp_14068 : 0 ≤ R := hR
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set R' : ℕ := ⌈R⌉₊ + 2 with hR'
  have h_le_hyp_3400 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one h_step_hyp_14068
    rw [hR']; push_cast; linarith
  have h_le_hyp_972 : (2 : ℝ) ≤ R' := by
    have : (0 : ℝ) ≤ (⌈R⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hR']; push_cast; linarith
  have h_le_hyp_4870 : 1 ≤ R' := by rw [hR']; omega
  have h_mem_hyp_4110 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_le_hyp_3400 core_arithmetic_exists_lem_758
  have h_eq_hyp_7540 : ∀ v, ∃ u : w.W.M.F, w.ConvexMeasureReductionNs2 u ∧ IsConvexMeasureEqPred84 u 1 (R' : ℝ) ∧ w.height_2 u ≤ B v ∧ dist u (y v) ≤ 2 ∧
      |u.integrable_integral_eq_of_tendsto_lem| ≤ 2 := by
    intro v
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := Ext.IsRat.convex_measure_prop_lem (hy v) (δ := 1) (R' := (R' : ℝ)) one_pos
      (by rw [hR']; push_cast; have := Nat.le_ceil R; linarith)
    exact ⟨u, h1, h2, h3, by linarith, by linarith⟩
  choose IsMvpolyPolyLtPred22 h_eq_hyp_7792 h_step_hyp_28526 h_mem_hyp_2902 h_step_hyp_314 h_step_hyp_55668 using h_eq_hyp_7540
  have h_step_hyp_41314 : ∀ {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (u : M.F), IsConvexMeasureEqPred84 u 1 (R' : ℝ) → ConvexMeasureNs2026.ConvexMeasureNs836 u R' := by
    intro K _ M u hu
    obtain ⟨hs, hr⟩ := hu
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R' : ℝ) + 1) (by linarith)
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (IsMvpolyPolyLtPred22 v) R' := fun v => h_step_hyp_41314 _ (h_step_hyp_28526 v)
  have h_step_hyp_16176 : ∀ v, norm_integral_eq_of_measurable_lem (IsMvpolyPolyLtPred22 v) ≤ norm_integral_eq_of_measurable_lem (y v) + 2 := by
    intro v
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyLtPred22 v) = dist (IsMvpolyPolyLtPred22 v) 0 := rfl
    have h2 : norm_integral_eq_of_measurable_lem (y v) = dist (y v) 0 := rfl
    rw [h1, h2]
    linarith [dist_triangle (IsMvpolyPolyLtPred22 v) (y v) 0, h_step_hyp_314 v]
  have h_step_hyp_52292 : ∀ v, (toF (𝔽 := L) (submoduleZmodDef_2 v)).det = 1 := by
    intro v
    have h1 := (algebraMap (𝓞 L) L).map_det (submoduleZmodDef_2 v)
    rw [RingHom.mapMatrix_apply, diff_det_eq_of_matrix_lem_6 v, map_one] at h1
    simpa [toF] using h1.symm
  obtain ⟨E, h_eq_hyp_752, h_step_hyp_38760, h_log_le_hyp_294, h_le_hyp_1800, h_le_hyp_1616⟩ : ∃ E : w.ArtinGaloisNs1830 k, (∀ v, E.z v = IsMvpolyPolyLtPred22 v) ∧ E.submoduleZmodDef_2 = submoduleZmodDef_2 ∧
      E.H = Hn ∧ (∀ v, E.R v = R') ∧ ∀ v, E.g v = toF (𝔽 := L) (submoduleZmodDef_2 v) :=
    ⟨{ g := fun v => toF (𝔽 := L) (submoduleZmodDef_2 v)
       det := fun v => by rw [h_step_hyp_52292 v]; exact one_ne_zero
       IsMatrixLePred24 := fun v v' hvw h => hap hvw (by
         have h2 : (((submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 : 𝓞 L)) : L) = 0 := by
           simp only [toF, Matrix.map_apply] at h
           push_cast
           rw [h]; ring
         exact_mod_cast h2)
       z := IsMvpolyPolyLtPred22
       R := fun _ => R'
       int := hint
       submoduleZmodDef_2 := submoduleZmodDef_2
       cast := fun _ => rfl
       one := diff_det_eq_of_matrix_lem_6
       fin := h_eq_hyp_7792
       H := Hn
       one_le := h_le_hyp_10888
       bound := hH }, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  set q : L × L := (((s₀ : 𝓞 L) : L), (1 : L)) with hq
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.snd h0
    simp [hq] at h1
  have h_step_hyp_20062 : E.MatrixLinearNs2764 q := by
    refine ⟨polynomial_rings_eq_lem_1442, fun v => ?_⟩
    intro h0
    apply hoff v
    have h2 : ((submoduleZmodDef_2 v 0 0 * s₀ + submoduleZmodDef_2 v 0 1 : 𝓞 L) : L) = 0 := by
      push_cast
      simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_le_hyp_1616, toF, hq] using h0
    exact_mod_cast h2
  have h_step_hyp_35148 := ArtinGaloisNs2854.witt_subspace_eq_lem_3204 w.toConvexMeasureReductionNs E h_step_hyp_20062
  set F := E.convex_measure_eq_lem_120 q with hF
  have h_step_hyp_37164 : E.matrixLinearDef_38.convex_measure_eq_lem_120 q = F := core_arithmetic_eq_lem_13646 E.toData2 h_step_hyp_20062
  have h_step_hyp_22030 : ConvexMeasureExactNs F E.PolynomialRingsNs1248 := by
    rw [← h_step_hyp_37164]; exact matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 E.toData2 polynomial_rings_eq_lem_1442)
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R' := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h_le_hyp_1800]
  have h_step_hyp_40508 : ∑ v, w.height_2 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => by rw [h_eq_hyp_752 v]; exact h_mem_hyp_2902 v
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_le_hyp_2402 : (E.PolynomialRingsNs1248 : ℝ) ≤ S := by rw [h_eq_hyp_1778]; linarith
  have hw := Ext.IsRat.matrix_linear_eq_lem_3254 h_step_hyp_35148 h_step_hyp_22030
  have h_le_hyp_1880 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_hyp_10888
  have h_le_hyp_3772 : w.height_2 F ≤
      ∑ v, B v + C * ∑ v, (norm_integral_eq_of_measurable_lem (y v) + 2) ^ 2 + C * (R + 3) * Real.log (2 * (R + 3)) := by
    have hM : w.height_2 F ≤ ∑ v, w.height_2 (E.z v) + C * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 +
        C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) :=
      h_eq_hyp_9254 E s₀ R' h_log_le_hyp_294.le hs₀ h_step_hyp_20062 h_le_hyp_4870 (fun v => by rw [h_eq_hyp_752 v]; exact hint v)
    have hN : ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤ ∑ v, (norm_integral_eq_of_measurable_lem (y v) + 2) ^ 2 := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [h_eq_hyp_752 v]
      have h0 : (0 : ℝ) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyLtPred22 v) := by
        have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyLtPred22 v) = dist (IsMvpolyPolyLtPred22 v) 0 := rfl
        rw [h1]; exact dist_nonneg
      nlinarith [h_step_hyp_16176 v, h0]
    have hL : (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R + 3)) := by
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * (R' : ℝ)) := Real.log_nonneg (by linarith)
      have hl : Real.log (2 * (R' : ℝ)) ≤ Real.log (2 * (R + 3)) :=
        Real.log_le_log (by linarith) (by linarith)
      calc (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ (R + 3) * Real.log (2 * (R' : ℝ)) :=
            mul_le_mul_of_nonneg_right h_le_hyp_3400 h_ne_zero_hyp_608
        _ ≤ (R + 3) * Real.log (2 * (R + 3)) := mul_le_mul_of_nonneg_left hl (by linarith)
    have h1 : C * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤ C * ∑ v, (norm_integral_eq_of_measurable_lem (y v) + 2) ^ 2 := mul_le_mul_of_nonneg_left hN hC
    have h2 : C * (R' : ℝ) * Real.log (2 * (R' : ℝ)) ≤ C * (R + 3) * Real.log (2 * (R + 3)) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hL hC
    linarith only [hM, h_step_hyp_40508, h1, h2]
  have h_step_hyp_12258 : F.integrable_integral_eq_of_tendsto_lem = ∑ v, (IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem := by
    rw [← h_step_hyp_37164, ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E.toData2 polynomial_rings_eq_lem_1442]; simp only [h_eq_hyp_752]
  have h_abs_le_hyp_112 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_12258]
    calc |∑ v, (IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(IsMvpolyPolyLtPred22 v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => h_step_hyp_55668 v
      _ = 2 * k := by simp [mul_comm]
  have hrange : (E.PolynomialRingsNs1248 : ℝ) + |F.integrable_integral_eq_of_tendsto_lem| ≤ k * (R + 3) + 2 * k := by
    rw [h_eq_hyp_1778]; linarith [h_mem_hyp_4110, h_abs_le_hyp_112]
  refine ⟨F.matrix_linear_eq_lem_3254, Ext.IsRat.mono hw hrange h_le_hyp_3772, ?_⟩
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_24526, h_step_hyp_38424⟩ := w.val_fld_6436.goodReduction E
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.PolynomialRingsNs1248 * (∑ v, w.height_2 (E.z v) + w.artinGaloisDef_1328 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) with hX
  set mvpoly_poly_det_exists_lem_2 : ℝ := (Fintype.card w.D : ℝ) with h_diff_on_diff_hyp_6
  have h_step_hyp_12426 : 0 < mvpoly_poly_det_exists_lem_2 := by
    haveI := w.ω.index_nonempty
    rw [h_diff_on_diff_hyp_6]; exact_mod_cast Fintype.card_pos
  have h_le_hyp_9738 : mvpoly_poly_det_exists_lem_2 ≤ S := le_trans w.val_fld_6436.convex_measure_le_lem_1108 hc
  have h_mem_hyp_1612 : mvpoly_poly_det_exists_lem_2 * X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
    have hr1 : (E.PolynomialRingsNs1248 : ℝ) = 0 ∨ 1 ≤ (E.PolynomialRingsNs1248 : ℝ) := by
      rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have h_le_hyp_1782 : (1 : ℝ) ≤ E.H := by rw [h_log_le_hyp_294]; exact h_le_hyp_1880
    have hlH : Real.log (E.H : ℝ) ≤ S := by rw [h_log_le_hyp_294]; exact diff_on_diff_exists_lem_8
    exact exp_le_lem_82 hS hc h_step_hyp_12426.le h_le_hyp_9738 h_step_hyp_53190 hr1 h_le_hyp_2402 (h_step_hyp_40508.trans hB) h_le_hyp_1782 hlH
  let f : CoreArithmeticNs226 L → ℝ := fun r => 16 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 r / δ ^ 2
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.IsMultiplicativeSpectrumPoint then f (w.convexMeasureDef_482 P hP) else 0
  have hg0 : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · have := h_step_hyp_11650 (w.convexMeasureDef_482 P ‹_›); positivity
    · exact le_rfl
  have h_step_hyp_2834 : ∑ P ∈ ω.S, g P * Real.log P ≤ 16 * E.PolynomialRingsNs1248 * (mvpoly_poly_det_exists_lem_2 * X) / δ ^ 2 := by
    let pa : ω.S → CoreArithmeticNs226 L := fun P => w.convexMeasureDef_482 P.1 (hω (Finset.mem_coe.2 P.2))
    have hpa : Function.Injective pa := by
      intro a b hab
      have : (pa a).1.P = (pa b).1.P := by rw [hab]
      exact Subtype.ext this
    have key : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = mvpoly_poly_det_exists_lem_2 * (f (pa P) * w.galoisLogCardDef (pa P)) := by
      intro P _
      have hP : P.1 ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 P.2)
      have hwt : w.galoisLogCardDef (pa P) = Real.log (P.1 : ℕ) / mvpoly_poly_det_exists_lem_2 := rfl
      have h_step_hyp_13988 : g P.1 = f (pa P) := by simp only [g, dif_pos hP]; rfl
      rw [hwt, h_step_hyp_13988, mul_comm mvpoly_poly_det_exists_lem_2, mul_assoc, div_mul_cancel₀ _ h_step_hyp_12426.ne']
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, mvpoly_poly_det_exists_lem_2 * (f (pa P) * w.galoisLogCardDef (pa P)) := Finset.sum_congr rfl key
      _ = mvpoly_poly_det_exists_lem_2 * ∑ r ∈ ω.S.attach.image pa, f r * w.galoisLogCardDef r := by
          rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
      _ = mvpoly_poly_det_exists_lem_2 * (16 * E.PolynomialRingsNs1248 / δ ^ 2 * ∑ r ∈ ω.S.attach.image pa, IsSumPrimeExistsPred2 r * w.galoisLogCardDef r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [f]
          ring
      _ ≤ mvpoly_poly_det_exists_lem_2 * (16 * E.PolynomialRingsNs1248 / δ ^ 2 * X) := by
          gcongr
          exact h_step_hyp_24526 _
      _ = 16 * E.PolynomialRingsNs1248 * (mvpoly_poly_det_exists_lem_2 * X) / δ ^ 2 := by ring
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω g hg0 (K := 1) one_pos h_step_hyp_2834)
    (core_arithmetic_le_lem_3470 hS hδ h_step_hyp_53190 h_le_hyp_2402 h_mem_hyp_1612 hΛ) ?_
  intro P _ h_step_hyp_13988 hP nd hinj hnd s hs polynomial_rings_eq_lem_5442 z
  set pr := w.convexMeasureDef_482 P hP
  have hfP : 16 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 pr / δ ^ 2 < 1 := by
    have := h_step_hyp_13988
    simp only [g, dif_pos hP] at this
    exact this
  have h_eq_hyp_2212 : 4 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 pr < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.PolynomialRingsNs1248 : ℝ) * IsSumPrimeExistsPred2 pr < δ ^ 2 := by
      rwa [div_lt_one (by positivity)] at hfP
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have h_step_hyp_26672 : ∀ u : w.W.M.F, w.zmodZmodDef P u = w.primeDef_126 pr u := fun u => by
    unfold CombinatoricsGraphNs232.zmodZmodDef; rw [dif_pos hP]; rfl
  have artin_galois_le_lem_3434 : ∀ v, w.ι P hP (submoduleZmodDef_2 v 0 0) ≠ 0 ∨ w.ι P hP (submoduleZmodDef_2 v 0 1) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (w.ι P hP) ((Matrix.det_fin_two (submoduleZmodDef_2 v)).symm.trans (diff_det_eq_of_matrix_lem_6 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := core_arithmetic_ne_zero_lem_628 (q₁ := w.ι P hP s₀) (q₂ := (1 : PrimeZmodPrimeStruct P))
    (Or.inr one_ne_zero) (by rw [mul_one]; exact polynomial_rings_eq_lem_5442)
  have h_step_hyp_39116 : ∀ v, w.ι P hP (submoduleZmodDef_2 v 0 0) * w.ι P hP s₀ + w.ι P hP (submoduleZmodDef_2 v 0 1) * 1 ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [Prod.smul_mk, smul_eq_mul]
    linear_combination c * h0
  have h_step_hyp_4994 : Pairwise fun v v' => w.ι P hP (submoduleZmodDef_2 v 0 0) * w.ι P hP (submoduleZmodDef_2 v' 0 1) ≠
      w.ι P hP (submoduleZmodDef_2 v 0 1) * w.ι P hP (submoduleZmodDef_2 v' 0 0) := by
    intro v v' hvw hm
    apply hvw
    apply hinj
    apply core_arithmetic_eq_lem_23794 (artin_galois_le_lem_3434 v) (hnd v)
    have hw := hnd v'
    rcases artin_galois_le_lem_3434 v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination w.ι P hP (submoduleZmodDef_2 v 0 0) * hw - (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v')).1 * hm + w.ι P hP (submoduleZmodDef_2 v 0 1) * hw
  have h_step_hyp_58096 : ∀ v, ((submoduleZmodDef_2 v).map (w.ι P hP)).det = 1 := by
    intro v
    have h1 := (w.ι P hP).map_det (submoduleZmodDef_2 v)
    rw [RingHom.mapMatrix_apply, diff_det_eq_of_matrix_lem_6 v, map_one] at h1
    exact h1.symm
  let E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k :=
    { g := fun v => (submoduleZmodDef_2 v).map (w.ι P hP)
      det := fun v => by rw [h_step_hyp_58096 v]; exact one_ne_zero
      IsMatrixLePred24 := h_step_hyp_4994
      z := fun v => w.primeDef_126 pr (IsMvpolyPolyLtPred22 v)
      R := fun _ => R'
      int := fun v => h_step_hyp_41314 _ ((ConvexMeasureReductionNs.convex_measure_prop_lem_1016 w.toConvexMeasureReductionNs pr).2 (h_step_hyp_28526 v)) }
  have h_exp_le_hyp_114 : E.ArtinGaloisNs1788 pr E' := by
    refine ⟨fun v => ?_, fun v => ?_, ?_⟩
    · show (submoduleZmodDef_2 v).map (w.ι P hP) = (E.submoduleZmodDef_2 v).map (w.ι P hP)
      rw [h_step_hyp_38760]
    · show w.primeDef_126 pr (IsMvpolyPolyLtPred22 v) = w.primeDef_126 pr (E.z v)
      rw [h_eq_hyp_752 v]
    · funext v
      exact (h_le_hyp_1800 v).symm
  have h_step_hyp_34240 : E'.MatrixLinearNs2764 (w.ι P hP s₀, (1 : PrimeZmodPrimeStruct P)) := by
    refine ⟨?_, fun v => h_step_hyp_39116 v⟩
    intro h0
    have h1 := congrArg Prod.snd h0
    simp at h1
  have e2 : pr.1.ι (1 : 𝓞 L) = (1 : PrimeZmodPrimeStruct P) := map_one _
  have h_step_hyp_13886 : E'.MatrixLinearNs2764 (pr.1.ι s₀, pr.1.ι (1 : 𝓞 L)) := by
    rw [e2]; exact h_step_hyp_34240
  have h_step_hyp_5626 : dist (w.primeDef_126 pr F) (E'.convex_measure_eq_lem_120 (w.ι P hP s₀, (1 : PrimeZmodPrimeStruct P))) < δ / 2 := by
    have h := (h_step_hyp_38424 pr E' h_exp_le_hyp_114).2 (s₀, 1) h_step_hyp_13886
    have matrix_linear_eq_lem_662 : (((1 : 𝓞 L)) : L) = (1 : L) := map_one _
    have h' : dist (w.primeDef_126 pr F) (E'.convex_measure_eq_lem_120 (w.ι P hP s₀, (1 : PrimeZmodPrimeStruct P))) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * IsSumPrimeExistsPred2 pr := by
      rw [hF, hq, ← e2, ← matrix_linear_eq_lem_662]; exact h
    have h0 := dist_nonneg (x := w.primeDef_126 pr F) (y := E'.convex_measure_eq_lem_120 (w.ι P hP s₀, (1 : PrimeZmodPrimeStruct P)))
    nlinarith only [h', h0, h_eq_hyp_2212, prop_fld_1244]
  let z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then w.primeDef_126 pr (IsMvpolyPolyLtPred22 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = w.zmodZmodDef P (IsMvpolyPolyLtPred22 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    show (if h : ∃ v', nd v' = nd v then w.primeDef_126 pr (IsMvpolyPolyLtPred22 h.choose) else 0) = _
    rw [dif_pos h, hinj h.choose_spec, h_step_hyp_26672]
  have h_lt_hyp_1960 : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s = E'.convex_measure_eq_lem_120 (w.ι P hP s₀, (1 : PrimeZmodPrimeStruct P)) := by
    rw [convex_measure_eq_lem_7620 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, core_arithmetic_eq_lem_770 E' _ hc0, core_arithmetic_eq_lem_13646 E' h_step_hyp_34240]
    · exact hnd v
    · exact ((hz' v).trans (h_step_hyp_26672 _)).symm
  have h_step_hyp_8962 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := CoreArithmeticNs24.convex_measure_eq_lem_1214 (w.A.res P)
  have hGH : dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, (dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2) := by
    calc dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z' s) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_lt_hyp_1960, h_step_hyp_26672]; exact h_step_hyp_5626.le
          · exact sum_eq_zero_lem_60 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (w.zmodZmodDef P (IsMvpolyPolyLtPred22 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          exact congrArg (δ / 2 + ·) (Finset.sum_congr rfl fun v _ => by rw [hz' v])
      _ ≤ δ / 2 + ∑ v, (dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2) := by
          refine add_le_add_right (Finset.sum_le_sum fun (v : Fin k) _ => ?_) (δ / 2)
          have h1 : dist (w.zmodZmodDef P (IsMvpolyPolyLtPred22 v)) (w.zmodZmodDef P (y v)) ≤ 2 := by
            rw [h_step_hyp_26672, h_step_hyp_26672]; exact (ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs pr _ _).trans (h_step_hyp_314 v)
          have h2 := dist_triangle (w.zmodZmodDef P (IsMvpolyPolyLtPred22 v)) (w.zmodZmodDef P (y v)) (z (nd v))
          linarith
  have h_abs_sum_le_hyp : (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem = ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem := by
    rw [sum_mem_lem_2038 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_hyp_3636 : dist (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := by
    set G := w.zmodZmodDef P F
    set H := convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := FilteredRingGrading.convex_measure_le_lem_2794 h_step_hyp_8962 G.matrix_linear_eq_lem_3254 H
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 h_step_hyp_8962, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_step_hyp_8962] at h1
    have h2 := FilteredRingGrading.abs_le_lem_1176 h_step_hyp_8962 G H
    have h3 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H.matrix_linear_eq_lem_3254)
    have h4 := dist_nonneg (x := G.matrix_linear_eq_lem_3254) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have core_arithmetic_eq_lem_23628 := abs_nonneg H.integrable_integral_eq_of_tendsto_lem
    have h7 := sq_abs H.integrable_integral_eq_of_tendsto_lem
    have hb2 : dist G.matrix_linear_eq_lem_3254 H.matrix_linear_eq_lem_3254 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have matrix_linear_eq_lem_2406 : dist G.matrix_linear_eq_lem_3254 H ^ 2 ≤ (dist G H + |H.integrable_integral_eq_of_tendsto_lem|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, core_arithmetic_eq_lem_23628]
    nlinarith only [matrix_linear_eq_lem_2406, h4, h5, core_arithmetic_eq_lem_23628]
  have h_step_hyp_35024 : w.zmodZmodDef P F.matrix_linear_eq_lem_3254 = (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 := by
    rw [h_step_hyp_26672, h_step_hyp_26672]; exact CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838 (Z := w.res pr) (y := F)
  calc dist (w.zmodZmodDef P F.matrix_linear_eq_lem_3254) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (w.zmodZmodDef P F).matrix_linear_eq_lem_3254 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) := by rw [h_step_hyp_35024]
    _ ≤ dist (w.zmodZmodDef P F) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) +
        |(convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s).integrable_integral_eq_of_tendsto_lem| := h_mem_hyp_3636
    _ ≤ δ / 2 + ∑ v, (dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2) + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
        rw [h_abs_sum_le_hyp] at *
        linarith
    _ ≤ ∑ v, dist (w.zmodZmodDef P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem| := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
