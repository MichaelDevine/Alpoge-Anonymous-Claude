module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem core_arithmetic_ne_zero_lem_262 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : IsExpNeZeroPred η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < logDef_38 η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have h_eq_hyp_6380 : (1.33 : ℝ) = 133 / 100 := by norm_num
  have h_eq_hyp_6864 : (1.47 : ℝ) = 147 / 100 := by norm_num
  have h_step_hyp_41014 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_eq_hyp_6380] at h1
  rw [h_eq_hyp_6864] at h2
  have core_arithmetic_exists_lem_758 : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast h_lt_hyp_660.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [h_step_hyp_41014]; linarith)
    rwa [Real.log_exp] at this
  unfold logDef_38
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem log_prop_lem_26 {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < logDef_38 η) (l : ℕ) : (IsCoreArithmeticLtPred40 r g l).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [IsCoreArithmeticLtPred40]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [IsCoreArithmeticLtPred40]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [IsCoreArithmeticLtPred40]
    rw [if_neg (by have := hg k; omega)]
  · intro j k coeff_ne_zero_of_val_lem
    simp only [IsCoreArithmeticLtPred40] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h
    · exact hs k (by omega)
    · exact absurd rfl coeff_ne_zero_of_val_lem

theorem log_prop_lem_22 {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (IsLogLePred52 r η k₀ i).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [IsLogLePred52]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [IsLogLePred52]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [IsLogLePred52]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k coeff_ne_zero_of_val_lem
    simp only [IsLogLePred52] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem <;> first
      | exact absurd rfl coeff_ne_zero_of_val_lem
      | exact ⟨by omega, by omega⟩

theorem core_arithmetic_eq_lem_24588 {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : IsExpNeZeroPred6 cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : IsExpNeZeroPred η m (fun α : ArtinGaloisNs2458 m r Λ => coreArithmeticDef_914 f α) := by
  refine ⟨fun α k => ?_, fun α k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [coreArithmeticDef_914]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [coreArithmeticDef_914] at coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_zero_lem_46 : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ core_arithmetic_eq_zero_lem_46

theorem core_arithmetic_le_lem_4196 {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (h_le_hyp_6070 : η ≤ 1 / 10000) (hβ : 0 < β) (h_le_hyp_2972 : β ≤ 1 / 500) (hP : IsExpNeZeroPred6 cp m η f) :
    ∀ (α : ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), IsExpLtPred6 η β k → ⌊cp * m / 2⌋₊ ≤ coreArithmeticDef_914 f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have h_step_hyp_27294 : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have mvpoly_poly_ideal_exists_lem_42 : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, h_step_hyp_27294]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, h_step_hyp_27294]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have h_le_hyp_7764 : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_witt_le_hyp := α.2
  simp only [coreArithmeticDef_914]
  omega

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
