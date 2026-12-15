import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4

section

open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem coreArithmeticDef_1504)
open Arithmetic2.E.CoreArithmeticNs4020 (IsCoreArithmeticExistsPred474 MatrixLinearNs106 CoreArithmeticStruct144 IsCoreArithmeticExistsPred14)

namespace CoreArithmeticNs1286

variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
  [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_6 (num : CoreArithmeticNs4020.IsCoreArithmeticLePred426) (zero : CoreArithmeticNs4020.IsCoreArithmeticLePred92) (succ : CoreArithmeticNs4020.IsCoreArithmeticLePred458)
    (small : CoreArithmeticNs4020.IsAbsExistsPred244) (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s) (hA : d.IsLogLePred30 C)
    (adm : MatrixLinearNs106 n 6 s)
    (h_mem_hyp_212 : ∀ p, IsCoreArithmeticExistsPred474 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : towerBound → ℤ) (hV : ArtinGaloisNs1154 s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 (ex n j)) :
    ∃ y, IsRat d y (coeff_abs_eq_zero_lem s + 1) (s.lam ^ 256) ∧
        Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (coreArithmeticDef_1504 s 6) (coreArithmeticDef_1504 s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518 s adm.ok
  have e : ((s.idealNormIdealDiscrDef_2 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : ConvexMeasureNs90 (𝒮 p).W) (L : WittSubspaceNs138 D (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact h_mem_hyp_212 p
  choose D L link using low
  let T : CoreArithmeticStruct144 6 𝒮 := ⟨D, L, fun p => (tensor_liouville_exists_lem_56 (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → IsCoreArithmeticExistsPred14 d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end CoreArithmeticNs1286

theorem core_arithmetic_eq_lem_9506 : CoreArithmeticNs1286 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_mem_hyp_212 j hj z hz hz'
  have facts := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14 (n := n) hA (le_refl 10)).and
    ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := 10) (by omega)).and
        ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by omega)).and
    ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 1 6 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))
        (by have := adm.exponent; omega)).and
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288.and (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))))))))
        s adm.ok
  obtain ⟨matrix_linear_mem_lem_1702, submoduleDef_50, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, matrix_eq_zero_lem_168⟩ := facts
  have hL := exp_abs_le_lem_14 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) matrix_eq_zero_lem_168])) (one_le_pow₀ matrix_eq_zero_lem_168)) hbase
  have size : Real.exp z ≤ s.matrix_linear_le_lem_4 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.CoreArithmeticNs2686 n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.ArtinGaloisStruct12 n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.CoreArithmeticNs2686, Real.exp_log (by linarith)]
      _ ≤ (s.ArtinGaloisStruct12 n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := CoreArithmeticNs1286.polynomial_rings_prop_of_mvpoly_poly_lem_6 num zero succ small 𝒮 hA adm h_mem_hyp_212 hj _ (submoduleDef_50 z _ hz hL)
    fun ω => (exp_abs_le_lem_26 (by linarith) 0 ω).trans size
  exact matrix_linear_mem_lem_1702 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.convex_measure_le_lem_3974 j hj).eqv, (𝒮 p).T.convex_measure_prop_lem_922 j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end Arithmetic2.E.CoreArithmeticNs3914

end

end

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem coreArithmeticDef_1504 MatrixLinearNs108)

private theorem core_arithmetic_le_lem_4212 {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem polynomial_rings_le_lem {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem log_le_lem_294 {J Δ : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log J := Real.log_nonneg matrix_eq_zero_lem_168
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have det_eq_lem_278 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem matrix_linear_eq_lem_6056 [K : ConvexMeasureSitesNs] {n : ℕ} [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)]
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s) : 16 ≤ coeff_abs_eq_zero_lem s ∧ coeff_abs_eq_zero_lem s ≤ s.lam ∧ 20 ≤ s.CoreArithmeticNs2686 n 10 ∧ 0 ≤ MatrixLinearNs108 s ∧
      MatrixLinearNs108 s ≤ s.lam ∧ s.lam ^ 219 + MatrixLinearNs108 s * (n * (s.CoreArithmeticNs2686 n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))) s hs
  obtain ⟨polynomial_rings_eq_lem_2624, core_arithmetic_prop_lem_1342, -⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518 s hs
  obtain ⟨hΔ, h_step_hyp_18922, -⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676 s hs
  change 0 ≤ MatrixLinearNs108 s at σ₀
  change MatrixLinearNs108 s ≤ s.lam at σ
  have hn := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 _ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_126 n 10)
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))) s hs
  have hT := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4334 n
  have hl : 2 ≤ s.lam := by linarith
  have h_le_hyp_12040 : (n : ℝ) * (s.CoreArithmeticNs2686 n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at h_step_hyp_18922 ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_18922 h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, core_arithmetic_prop_lem_1342, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.convex_measure_eventually_lem_4 K.prop_fld_234⟩
  have := mul_le_mul σ h_le_hyp_12040 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem core_arithmetic_le_lem_1260 {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (matrix_eq_zero_lem_168 : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have val_fld_4140 : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := matrix_eq_zero_lem_168
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) val_fld_4140
  nlinarith [mul_le_mul_of_nonneg_left val_fld_4140 (show 0 ≤ J by linarith)]

theorem core_arithmetic_eq_lem_23550 : IsCoreArithmeticEqPred2502 := by
  intro least matrixDef_316 K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, core_arithmetic_prop_lem_1342, hΔ, σ₀, σ, hσ, hnl, h_eq_hyp_502⟩ := matrix_linear_eq_lem_6056 (n := n) hs
  have wide : ArtinGaloisNs1314 n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) h_eq_hyp_502
  set L := s.lam ^ 256 with hL
  have h_lt_hyp_1648 : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg matrix_eq_zero_lem_168]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have h_le_hyp_11796 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg matrix_eq_zero_lem_168])
    linarith
  set u := coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s) with hu
  set v := √(coeff_abs_eq_zero_lem s) with core_arithmetic_eq_lem_15176
  have h_val_hyp_28 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have h_eq_hyp_9068 : v * v = coeff_abs_eq_zero_lem s := Real.mul_self_sqrt (by linarith)
  have abs_sum_le_lem_246 : 0 < v := by linarith
  have h_ne_zero_hyp_810 : 0 ≤ u := by
    rw [hu, coreArithmeticDef_1102, ← core_arithmetic_eq_lem_15176]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) abs_sum_le_lem_246.le
  have h_step_hyp_45252 : coreArithmeticDef_1504 s 5 = v * u := by
    rw [hu, coreArithmeticDef_1102, coreArithmeticDef_1504, ← core_arithmetic_eq_lem_15176]
    field_simp
  have h_le_hyp_7230 : 2 * coreArithmeticDef_1504 s 6 ≤ u := by
    have core_arithmetic_eq_lem_23628 : coreArithmeticDef_1504 s 6 = coreArithmeticDef_1504 s 5 * (v⁻¹ * v⁻¹) := by
      rw [coreArithmeticDef_1504, coreArithmeticDef_1504, ← h_eq_hyp_9068]
      ring
    have h5 : u = coreArithmeticDef_1504 s 5 * v⁻¹ := by rw [h_step_hyp_45252]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ coreArithmeticDef_1504 s 5 := by rw [coreArithmeticDef_1504]; positivity
    rw [core_arithmetic_eq_lem_23628, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have h_le_hyp_3868 : 0 ≤ coreArithmeticDef_1504 s 6 := by rw [coreArithmeticDef_1504]; positivity
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i ≤ n, 5 * R ^ i * u ≤ coreArithmeticDef_1504 s 5 := fun i hi => by
    rw [h_step_hyp_45252]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ h_ne_zero_hyp_810]
  have h_le_hyp_3772 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ coeff_abs_eq_zero_lem s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have det_eq_lem_278 : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      MatrixLinearNs108 s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    core_arithmetic_le_lem_1260 hl h_eq_hyp_502 σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.CoreArithmeticNs2686 n 10 ≤ z → z ≤ 2 * s.J →
      Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (MatrixLinearNs108 s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1
          (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_3430 (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * coreArithmeticDef_1504 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (MatrixLinearNs108 s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * coreArithmeticDef_1504 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact core_arithmetic_le_lem_4212 hx h_ne_zero_hyp_810 (by linarith) ((Nat.cast_le.2 hr).trans h_le_hyp_11796)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact polynomial_rings_le_lem hx h_lt_hyp_1648 ((Nat.cast_le.2 hr).trans h_le_hyp_11796)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.CoreArithmeticNs2686 n 10 ≤ w → w ≤ 30 * s.CoreArithmeticNs2686 n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ MatrixLinearNs108 s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.CoreArithmeticNs2686 n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.CoreArithmeticNs2686 n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := ConvexMeasureNs64.log_le_lem_674 (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans h_le_hyp_11796
        have H₂ := ih (by omega) (w - Real.log (IsLogExpEventuallyPred w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := deriv_coeff_nat_deg_le_lem_6 (j + 1) hj
        have p₀ := deriv_coeff_nat_deg_le_lem_6 j (by omega)
        have g₁ := h_le_hyp_3772 (j + 1) hj
        have g₀ := h_le_hyp_3772 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ coreArithmeticDef_1504 s 5 := by linarith
        have h_le_hyp_11480 : MatrixLinearNs108 s * ((j : ℝ) + 1) * (w / 2 + s.CoreArithmeticNs2686 n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := det_eq_lem_278 ((j : ℝ) + 1) (w / 2 + s.CoreArithmeticNs2686 n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have h_le_hyp_440 := det_eq_lem_278 j (w - Real.log (IsLogExpEventuallyPred w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := matrixDef_316 (j := j) 𝒮 w (2 * coreArithmeticDef_1504 s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (MatrixLinearNs108 s * ((j : ℝ) + 1) * (w / 2 + s.CoreArithmeticNs2686 n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (MatrixLinearNs108 s * j * (w - Real.log (IsLogExpEventuallyPred w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ h_le_hyp_11480 h_le_hyp_440 H H₂
        refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 D (le_of_eq (by push_cast; ring)) ?_
        have mvpoly_poly_supp_mem_lem_114 := mul_le_mul_of_nonneg_left (ConvexMeasureNs64.convex_measure_le_lem_2994 (Δ := s.CoreArithmeticNs2686 n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination mvpoly_poly_supp_mem_lem_114 + hσ
      obtain ⟨α, -, -, HP⟩ := ConvexMeasureNs64.convex_measure_exists_lem_160 (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (log_le_lem_294 matrix_eq_zero_lem_168 (by linarith)))
      refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end Arithmetic2.E.CoreArithmeticNs3914

end
