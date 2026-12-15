module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsExists114
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureExists
import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2662

theorem convex_measure_le_lem_2408 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel artin_galois_eq_lem_8704]

end ArtinGaloisNs2662

open ArtinGaloisNs2662

theorem CombinatoricsGraphNs232.log_prop_lem_4 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) (π π' : Fin k → ConvexMeasureNs406 CombinatoricsGraphNs16)
    (hπ : ∀ v, (π v).CombinatoricsGraphNs34 ∧ (π' v).CombinatoricsGraphNs34) (hn : ∀ v, norm_integral_eq_of_measurable_lem (w.W.F (π v)) ≤ σ ∧ norm_integral_eq_of_measurable_lem (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.artinGaloisDef_1328 * (σ + 1) + 40 * w.artinGaloisDef_1328 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        ConvexMeasureLatNs (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.ConvexMeasureNs2124 (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.zmodZmodDef P (y v)) ((w.zmodZmodDef P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, h_step_hyp_57512, h_log_le_hyp_990, hΛ⟩, hω, h_le_hyp_7092⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := by
    rcases le_or_gt w.artinGaloisDef_1328 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_hyp_7092
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have val_fld_2938 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_hyp_57512
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have val_fld_4718 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_log_le_hyp_998 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  have h_log_hyp_372 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_le_hyp_11494 : (0 : ℝ) < σ := by linarith
  have h_eq_hyp_6070 : 10 ^ 7 * S ^ 6 ≤ G := (convex_measure_le_lem_2408 (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans h_step_hyp_57512
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have val_fld_3972 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have val_fld_1558 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have val_fld_2704 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have val_fld_6544 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 h_ne_zero_hyp_1506.le) (inv_le_one_of_one_le₀ val_fld_2938)
  have h_le_hyp_576 : 1 / G ^ 2 ≤ δ := by rw [h_step_hyp_59250, inv_pow, one_div]
  have h_le_hyp_64 : 100 ≤ G ^ 2 := by nlinarith [h_eq_hyp_6070, val_fld_4718]
  have h_le_hyp_14384 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hΛ
  set CoreArithmeticNs428 : ℝ := Real.log (σ * G ^ 2) with h_le_hyp_1048
  have h_scheme_hyp_4 : Real.log (σ / δ) = CoreArithmeticNs428 := by rw [h_step_hyp_59250, inv_pow, div_inv_eq_mul]
  have h_le_hyp_2642 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ val_fld_2938)
  have h_le_hyp_4022 : 0 ≤ CoreArithmeticNs428 := Real.log_nonneg h_le_hyp_2642
  have h_finrank_le_hyp_28 : CoreArithmeticNs428 ≤ 3 * S := by
    rw [h_le_hyp_1048, Real.log_mul h_le_hyp_11494.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log h_le_hyp_11494 h_log_height_hyp_40
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + CoreArithmeticNs428) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + CoreArithmeticNs428) ≤ S * (1 + 3 * S) := mul_le_mul h_log_height_hyp_40 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + CoreArithmeticNs428)) := by rw [hr]; ring
    have matrix_linear_eq_zero_lem_1192 : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have h_log_eq_hyp_6 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => prime_le_of_log_lem_2 w (hπ v).1 hσ prop_fld_1244 hδ1 (hn v).1
  choose p' hp' using fun v => prime_le_of_log_lem_2 w (hπ v).2 hσ prop_fld_1244 hδ1 (hn v).2
  simp only [h_scheme_hyp_4] at hp hp'
  have h_eq_hyp_8782 : R ≤ G ^ 2 := by linarith
  have h_le_hyp_12014 : r ≤ G ^ 2 := by linarith
  have h_le_hyp_7698 : B ≤ G ^ 2 := hB.trans val_fld_4718
  have h_eq_hyp_352 : w.artinGaloisDef_1328 * (σ + 1) ≤ G := by
    have h1 : w.artinGaloisDef_1328 * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right h_mem_hyp_1054 (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have h_step_hyp_15660 : w.artinGaloisDef_1328 * (σ + 1) ≤ G ^ 2 := h_eq_hyp_352.trans val_fld_4718
  have h_le_hyp_1118 : w.artinGaloisDef_1328 ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    log_exists_lem_28 w ω hω h_le_hyp_64 h_le_hyp_1118 h_le_hyp_576 hδ1 h_eq_hyp_8782 h_le_hyp_12014 h_le_hyp_7698 h_step_hyp_15660 h_le_hyp_14384 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.artinGaloisDef_1328 * (σ + 1) + 10 * w.artinGaloisDef_1328 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [h_log_eq_hyp_6]
    have polynomial_rings_eq_lem_148 : 0 ≤ w.artinGaloisDef_1328 * Real.log G := mul_nonneg hc0 h_log_le_hyp_998
    have h0 : w.artinGaloisDef_1328 * Real.log G ≤ S * S := mul_le_mul h_mem_hyp_1054 h_log_le_hyp_990 h_log_le_hyp_998 hS0.le
    have h1 : w.artinGaloisDef_1328 * Real.log G * (R + r + 1) ≤ w.artinGaloisDef_1328 * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) polynomial_rings_eq_lem_148
    have h_eq_hyp_8490 : w.artinGaloisDef_1328 * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (convex_measure_le_lem_2408 (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans h_step_hyp_57512
    have e : 10 * w.artinGaloisDef_1328 * (R + r + 1) * (2 * Real.log G) = 20 * (w.artinGaloisDef_1328 * Real.log G * (R + r + 1)) := by ring
    have val_fld_4290 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    log_exists_lem_28 w ω hω h_le_hyp_64 h_le_hyp_1118 h_le_hyp_576 hδ1 hR₁ h_le_hyp_12014 hB₁ h_step_hyp_15660 h_le_hyp_14384 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [h_log_eq_hyp_6]
    have e : B + 2 * w.artinGaloisDef_1328 * (σ + 1) + 40 * w.artinGaloisDef_1328 * (R + (40 * σ * (1 + CoreArithmeticNs428) + 4) + 1) * Real.log G -
        (B + w.artinGaloisDef_1328 * (σ + 1) + 10 * w.artinGaloisDef_1328 * (R + r + 1) * (2 * Real.log G) + w.artinGaloisDef_1328 * (σ + 1) +
          10 * w.artinGaloisDef_1328 * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.artinGaloisDef_1328 * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 h_log_le_hyp_998) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have core_arithmetic_eq_lem_15176 : ∀ v, ω.ConvexMeasureNs2124 (δ + δ) fun P =>
        (dist (w.zmodZmodDef P (w₂ v)) (w.zmodZmodDef P (w₁ v) ⊞₂ w.zmodZmodDef P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.zmodZmodDef P (w₁ v)) (w.zmodZmodDef P (p' v)) + δ) ∧
        (dist (w.zmodZmodDef P (w₁ v)) (w.zmodZmodDef P u ⊞₂ w.zmodZmodDef P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.zmodZmodDef P u) (w.zmodZmodDef P (p v)) + δ) :=
      fun v => ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω Finset.univ (fun _ => δ + δ) _ fun v _ => core_arithmetic_eq_lem_15176 v
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω core_arithmetic_eq_lem_7230 ?_ fun P h_step_hyp_36616 hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [h_step_hyp_59250]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have h_mem_hyp_646 : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 h_step_hyp_36616)
      have hpP := (hp v).2.2 P h_mem_hyp_646
      have h_eq_hyp_9794 := (hp' v).2.2 P h_mem_hyp_646
      have hmid : dist (w.zmodZmodDef P u ⊞₂ w.zmodZmodDef P (p v)) (w.zmodZmodDef P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w.zmodZmodDef P u) (w.zmodZmodDef P (p v)) (w.zmodZmodDef P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.zmodZmodDef P (w₂ v)) ((w.zmodZmodDef P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.zmodZmodDef P (w₂ v)) (w.zmodZmodDef P (w₁ v) ⊞₂ w.zmodZmodDef P (p' v)) +
              dist (w.zmodZmodDef P (w₁ v) ⊞₂ w.zmodZmodDef P (p' v))
                ((w.zmodZmodDef P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.zmodZmodDef P (w₁ v)) (w.zmodZmodDef P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.zmodZmodDef P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [h_step_hyp_59250]; ring

end AnalyticZeroFree.Field.Quantitative
