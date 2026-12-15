module

public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs38LogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
public import Proofs.ArtinGalois.ConvexMeasureNs2076SumMem1888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340.ArtinGaloisNs2822
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2008 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem artin_galois_le_lem_1158 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1354 f h η β j μ ≤ 1 := by
  rcases artin_galois_eq_zero_lem_304 f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem artin_galois_prop_lem_620 {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    sumDef_150 (n := k) f h η t j μ ≤ k := by
  unfold sumDef_150
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => artin_galois_le_lem_2008 _ _ _ _ _
    _ = k := by simp

theorem artin_galois_le_lem_1666 {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem artin_galois_le_of_card_lem_14 {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := artin_galois_le_lem_1666 (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem artin_galois_le_lem_1734 {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold ArtinDedekindLSeries.ConvexMeasureNs188.rho
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem artin_galois_le_of_prime_lem_34 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {ω : ConvexMeasureNs10} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : ConvexMeasureNs1968 ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (coeff_ne_zero_of_val_lem : artinGaloisDef_1354 f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := log_le_lem_1288 hW hw hP β j μ coeff_ne_zero_of_val_lem
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem artin_galois_eq_of_log_card_lem_4 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_le_hyp_5606 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_le_hyp_860 : ConvexMeasureNs1968 ω n k f β₀ h η) (h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    ConvexMeasureShapesNs ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => h_le_hyp_10786 P hP⟩
  · exact convex_measure_eq_lem_4526 (convex_measure_prop_lem_170 (artin_galois_prop_lem_1652 h_le_hyp_860 α.1) (artin_galois_prop_lem_1358 h_le_hyp_860 α.1.1) α.2.1) c₀
  · have core_arithmetic_eq_lem_15176 : (c₀ • CoreArithmeticNs1442 (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_le_hyp_5606).trans ?_
      simp only [CoreArithmeticNs1442, coreArithmeticDef_1914]
      have hb := artin_galois_le_lem_1158 f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (artin_galois_prop_lem_620 f h η α.1.1 m μ)
    calc ((c₀ • CoreArithmeticNs1442 (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast core_arithmetic_eq_lem_15176
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := artin_galois_le_of_card_lem_14 hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem artin_galois_eq_of_log_card_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {ω : ConvexMeasureNs10} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (h_le_hyp_5606 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_le_hyp_860 : ConvexMeasureNs1968 ω n k f β₀ h η) (h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    ConvexMeasureShapesNs ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := h_le_hyp_860.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => h_le_hyp_10786 P hP⟩
  · exact convex_measure_eq_lem_4526 (convex_measure_prop_lem_1524 hh (artin_galois_prop_lem_1652 h_le_hyp_860 α.1.1) (artin_galois_prop_lem_1358 h_le_hyp_860 α.1.1.1)
      (fun j μ coeff_ne_zero_of_val_lem => artin_galois_le_of_prime_lem_34 hW h_le_hyp_860 hP α.1.1 j μ coeff_ne_zero_of_val_lem) α.1.2) c₀
  · have core_arithmetic_eq_lem_15176 : (c₀ • artinGaloisDef_1022 (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le h_le_hyp_5606).trans ?_
      simp only [artinGaloisDef_1022, zmodDef_240]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (artin_galois_prop_lem_620 f h η α.1.1.1 m μ) ?_
      rcases artin_galois_eq_zero_lem_304 f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, h_le_hyp_15306⟩ := log_le_lem_1288 hW h_le_hyp_860 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact artin_galois_le_lem_1734 hh hμ1 h_le_hyp_15306 α.1.2
    calc ((c₀ • artinGaloisDef_1022 (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast core_arithmetic_eq_lem_15176
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := artin_galois_le_of_card_lem_14 hcard α.1.1

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340.ArtinGaloisNs2822
