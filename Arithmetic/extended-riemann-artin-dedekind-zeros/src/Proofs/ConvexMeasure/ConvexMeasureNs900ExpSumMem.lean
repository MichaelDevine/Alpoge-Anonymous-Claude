module
public import Proofs.ConvexMeasure.ConvexMeasureNs900ConvexMeasureStruct64

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532 ArtinDedekindLSeries.TensorLiouvilleNs168


namespace ConvexMeasureNs1302

theorem exp_sum_mem_lem_6 (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem log_exp_le_lem_34 {η : ℝ} (hη : 0 < η) : 0 ≤ logDef_38 η := by
  unfold logDef_38
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem log_exp_le_lem_24 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) : Real.exp (logDef_38 η * η) ≤ 2 := by
  have hc : ((logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold logDef_38
    exact Int.ceil_lt_add_one _
  have h1 : (logDef_38 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (logDef_38 η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (logDef_38 η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem exp_le_lem_538 (P : AbelianHeightsNs136) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold AbelianHeightsNs136.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem convex_measure_le_lem_952 (d : ℤ → ℕ) : ∀ j k, AbelianHeightsNs136.IsCoreArithmeticLtPred22 d j k ≤ 1 := by
  intro j k
  unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem convex_measure_le_lem_2490 (P : AbelianHeightsNs136) {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (logDef_38 η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (logDef_38 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (logDef_38 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold AbelianHeightsNs136.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (logDef_38 η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, logDef_38 η = T := ⟨_, (Int.toNat_of_nonneg (log_exp_le_lem_34 hη)).symm⟩
    have he := log_exp_le_lem_24 hη h_le_hyp_6070
    rw [hT] at he ⊢
    rw [exp_sum_mem_lem_6]
    push_cast at he
    linarith
  calc P.wt η m 0 (logDef_38 η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem sum_mem_lem_1708 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, AbelianHeightsNs136.wt (convexMeasureDef_310 m f (ℓ, i)) η m 0 (logDef_38 η) * g (ℓ, i).2 =
      wittSubspaceDef_860 η m f i * g i := by
    intro i
    rw [wittSubspaceDef_860, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => wittSubspaceDef_860 η m f s * g s) (m + 1)

end ConvexMeasureNs1302

theorem log_sum_le_lem_54 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) (h_le_hyp_860 : ConvexMeasureNs1968 η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (matrix_linear_eq_zero_lem_1192 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (h_step_hyp_4904 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (h_le_hyp_6188 : (m : ℝ) ≤ Θ) :
    logCardSumDef_2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) =
      logCardSumDef_2 h η m f e' E ∧
    0 ≤ logCardSumDef_2 h η m f e E ∧
    logCardSumDef_2 h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ wittSubspaceDef_860 η m f s) ∧ ∀ s, wittSubspaceDef_860 η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) := fun α =>
    ConvexMeasureNs1302.exp_le_lem_538 _ hη m 0 (logDef_38 η)
  have hw1 : ∀ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) ≤ m := fun α =>
    ConvexMeasureNs1302.convex_measure_le_lem_2490 _ hη h_le_hyp_6070 m (ConvexMeasureNs1302.convex_measure_le_lem_952 _)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * ((e' α.2 : ℝ) - e α.2) :=
      (ConvexMeasureNs1302.sum_mem_lem_1708 η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold logCardSumDef_2
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) h_ne_zero_hyp_608
    unfold logCardSumDef_2
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) h_step_hyp_4904
    linarith
  · have h_abs_hyp_36 : ∀ α : Λ × Fin (m + 1),
        AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans h_le_hyp_6188) (matrix_linear_eq_zero_lem_1192 _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have val_fld_1674 : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left val_fld_1674 (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold logCardSumDef_2
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => ConvexMeasureNs1302.exp_le_lem_538 _ hη m 0 (logDef_38 η)
  · intro s
    calc wittSubspaceDef_860 η m f s ≤ ∑ h_step_hyp_34762 : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => ConvexMeasureNs1302.convex_measure_le_lem_2490 _ hη h_le_hyp_6070 m (ConvexMeasureNs1302.convex_measure_le_lem_952 _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs900
