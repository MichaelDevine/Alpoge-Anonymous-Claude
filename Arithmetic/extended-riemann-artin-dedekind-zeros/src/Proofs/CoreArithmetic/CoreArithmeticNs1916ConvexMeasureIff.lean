module
public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmetic740
import Proofs.CoreArithmetic.CoreArithmeticNs2542CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs712MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs620MatrixLinearLe
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart5
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.CoreArithmeticNs1916

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_iff_lem_280 (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem convex_measure_iff_lem_310 (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem convex_measure_le_lem_2756 (q : ℕ) (a : ℝ) :
    (convexMeasureDef_428 (0 : M.F) q).step a = sum_eq_of_has_deriv_lem fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [convexMeasureDef_428, convexMeasureDef_684, ConvexMeasureRingNs.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_ne_zero_lem_168, sub_nonpos]

theorem convex_measure_eq_lem_4908 (q : ℕ) (a : ℝ) :
    (convexMeasureDef_428 (0 : M.F) q).step a = (convexMeasureDef_428 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [convex_measure_le_lem_2756, convex_measure_le_lem_2756]
  simp only [convex_measure_iff_lem_280 a]

theorem core_arithmetic_eq_lem_9562 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ x : ℝ) :
    IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ x = (((b : ℤ) * ⌊(x / κ + MatrixLinearNs1918 + θ) / b⌋ : ℤ) : ℝ) := by
  unfold IsCoreArithmeticLtPred72
  push_cast
  ring

theorem abs_le_of_matrix_det_lem_2 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step a = ⨆ t ∈ {t | a ≤ IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ t}, (c.step t).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  simp only [IsMvpolyPolyMvpolyLePred2, FilteredRingGrading.abs_le_lem_2240, CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106]

theorem core_arithmetic_eq_of_matrix_det_lem_20 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step a = (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [abs_le_of_matrix_det_lem_2, abs_le_of_matrix_det_lem_2]
  simp only [Set.mem_setOf_eq, core_arithmetic_eq_lem_9562, convex_measure_iff_lem_310 a]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908.CoreArithmeticNs1916

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_of_matrix_det_lem (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step a = (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CoreArithmeticNs2542.core_arithmetic_eq_lem_8176 (CoreArithmeticNs1916.convex_measure_eq_lem_4908 q) (CoreArithmeticNs1916.core_arithmetic_eq_of_matrix_det_lem_20 c hg hκ b MatrixLinearNs1918 θ q) a

theorem core_arithmetic_le_of_matrix_det_lem_6 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤) {q n : ℕ} (hn : 2 * MatrixLinearNs1918 ≤ n) (hnq : n ≤ q) :
    coreArithmeticDef_740 q MatrixLinearNs1918 (n - 2 * MatrixLinearNs1918) (polyMatrixMatrixDef g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ)))) ≤
      (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
  have h_le_hyp_5262 : κ ≠ 0 := hκ.ne'
  have h_lt_hyp_1746 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ t → (c.step t).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤ (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step x := by
    intro t x hx
    rw [CoreArithmeticNs1916.abs_le_of_matrix_det_lem_2]
    exact le_iSup₂_of_le t hx le_rfl
  have h_step_hyp_26214 : IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ (-κ * ((MatrixLinearNs1918 : ℝ) - b)) = b := by
    unfold IsCoreArithmeticLtPred72
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h_le_hyp_5262]
    have h2 : ⌊(-((MatrixLinearNs1918 : ℝ) - b) + MatrixLinearNs1918 + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ h_lt_hyp_1746]; linarith
      · rw [Int.cast_one, div_lt_iff₀ h_lt_hyp_1746]; linarith
    rw [h2]
    push_cast
    ring
  have h_step_hyp_35610 : ∀ x : ℝ, x < 0 → (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((MatrixLinearNs1918 : ℝ) - b)) x (by rw [h_step_hyp_26214]; linarith)
    rwa [htop _ le_rfl, MatrixLinearNs254.convex_measure_eq_of_matrix_det_lem_18 hg, convex_measure_eq_lem_6178] at h
  have h_step_hyp_24042 : ∀ i ∈ matrixDef_852 MatrixLinearNs1918 b, i ≤ 2 * MatrixLinearNs1918 ∧ IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ (κ * ((i : ℝ) - MatrixLinearNs1918 - θ)) = i := by
    intro i hi
    simp only [matrixDef_852, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, core_arithmetic_eq_lem_1694⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * MatrixLinearNs1918 / b) * b := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_1694
        _ ≤ 2 * MatrixLinearNs1918 := Nat.div_mul_le_self _ _
    · unfold IsCoreArithmeticLtPred72
      rw [mul_div_cancel_left₀ _ h_le_hyp_5262]
      have h3 : (((k * b : ℕ) : ℝ) - MatrixLinearNs1918 - θ + MatrixLinearNs1918 + θ) / b = (k : ℝ) := by
        rw [div_eq_iff h_lt_hyp_1746.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ≤ (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
    show _ ≤ (convexMeasureDef_428 (0 : M.F) q ⊞₂ IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_hyp_35610 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ matrixDef_852 MatrixLinearNs1918 b, ((c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g i).map
      (matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i q) ≤ (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_le_lem_352, hri⟩ := h_step_hyp_24042 i hi
    have core_arithmetic_prop_lem_2620 : i ≤ n := norm_le_lem_352.trans hn
    have matrix_eq_zero_lem_168 := MatrixLinearNs712.matrix_linear_le_of_matrix_det_lem_32 (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) hg core_arithmetic_prop_lem_2620 hnq
    have hC := MatrixLinearNs620.matrix_linear_le_lem_2314 ((c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g i) (n - i) q
    have h_det_ne_zero_hyp_60 : (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ≤ (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (convexMeasureDef_428 (0 : M.F) q).anti (by push_cast [core_arithmetic_prop_lem_2620]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓ (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
      show _ ≤ (convexMeasureDef_428 (0 : M.F) q ⊞₂ IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)
      rw [FilteredRingGrading.convex_measure_prop_lem_1492]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [core_arithmetic_prop_lem_2620]
      linarith
    calc _ ≤ ((convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g q) ⊓
          (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (matrix_eq_zero_lem_168.trans (le_of_eq (sup_comm _ _))) hC
      _ = (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓
          (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ h_det_ne_zero_hyp_60
      _ ≤ _ := sup_le hU hJC
  unfold coreArithmeticDef_740
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
  unfold polyMatrixMatrixDef
  refine iSup₂_le fun i hi => ?_
  have norm_le_lem_352 := (h_step_hyp_24042 i hi).1
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4, CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * MatrixLinearNs1918 + (2 * MatrixLinearNs1918 - i) = n - i by omega]
  exact hV i hi

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908
