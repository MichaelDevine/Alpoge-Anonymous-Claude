module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532ArtinGaloisLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs1328
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532

def convexMeasureDef_414 (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem convex_measure_eq_lem_3822 {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    convexMeasureDef_414 N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem convex_measure_eq_lem_1298 {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    convexMeasureDef_310 r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_414 N r M' (Sum.inl a)) =
      AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [convex_measure_eq_lem_3822]
  unfold convexMeasureDef_310 convexMeasureDef_848
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem convex_measure_eq_lem_4478 {N r M' : ℕ} (e₀ artinGaloisDef_162 : ℕ) (a : Fin N × Fin r × Fin M') :
    convexMeasureDef_632 r (convexMeasureDef_286 e₀ artinGaloisDef_162) (convexMeasureDef_414 N r M' (Sum.inl a)) = 2 ^ artinGaloisDef_162 := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [convex_measure_eq_lem_3822]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else artinGaloisDef_162) = 2 ^ artinGaloisDef_162
  simp [h1]

theorem convex_measure_prop_lem_1620 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (h_le_hyp_860 : ConvexMeasureNs1968 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (convexMeasureDef_310 m f α).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold AbelianHeightsNs136.ConvexMeasureSitesNs2 convexMeasureDef_310 convexMeasureDef_848 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_step_hyp_38906
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_step_hyp_38906 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have h_inj_hyp_240 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k coeff_ne_zero_of_val_lem
    dsimp only at coeff_ne_zero_of_val_lem
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_zero_lem_46 : f α.1 k ≠ 0 := by omega
    obtain ⟨core_arithmetic_exists_lem_758, matrix_linear_eq_lem_5150⟩ := h_le_hyp_860 α.1 k core_arithmetic_eq_zero_lem_46
    refine ⟨core_arithmetic_exists_lem_758, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_5150
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logDef_38
    exact Int.lt_ceil.mpr (by linarith)

theorem log_le_lem_734 {η : ℝ} (hη : 0 < η) : 0 ≤ logDef_38 η := by
  unfold logDef_38
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem convex_measure_le_lem_3366 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) : (logDef_38 η : ℝ) * η ≤ 1 := by
  unfold logDef_38
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem convex_measure_le_lem_3790 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) ≤ 3 * m := by
  have hd : ∀ k, convexMeasureDef_848 m f α k ≤ m := fun k => by
    unfold convexMeasureDef_848
    have := hf α.1 k
    have := α.2.isLt
    omega
  have h_prod_ne_zero_hyp_6 := log_le_lem_734 hη
  have h_lt_hyp_1136 := convex_measure_le_lem_3366 hη h_le_hyp_6070
  have hc : (((logDef_38 η).toNat : ℕ) : ℝ) = (logDef_38 η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h_prod_ne_zero_hyp_6
  have hsum := ConvexMeasureNs304.card_ne_of_sum_lem η (logDef_38 η).toNat
  rw [Int.toNat_of_nonneg h_prod_ne_zero_hyp_6, hc] at hsum
  have he : Real.exp ((logDef_38 η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr h_lt_hyp_1136).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold convexMeasureDef_310
  rw [ConvexMeasureNs304.exp_sum_mem_lem_22 _ η m 0 (logDef_38 η) hd]
  calc ∑ k ∈ Finset.Ico 0 (logDef_38 η), (convexMeasureDef_848 m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (logDef_38 η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (ConvexMeasureNs304.artin_galois_le_lem_98 hη.le k)
    _ = m * (Real.exp ((logDef_38 η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem card_le_of_log_lem {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    logCardSumDef_2 h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold logCardSumDef_2
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_4022 : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170) (hL 0)
  have h_abs_hyp_36 : ∀ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := convex_measure_le_lem_3790 hη h_le_hyp_6070 f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170
    calc AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * e α.2 * Real.log 2
        = AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs1328
