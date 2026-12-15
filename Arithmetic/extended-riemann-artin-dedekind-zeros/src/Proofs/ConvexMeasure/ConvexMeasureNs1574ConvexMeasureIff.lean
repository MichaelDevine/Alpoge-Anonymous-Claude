module

public import Proofs.CoreArithmetic.ConvexMeasureNs222CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1810Matrix394
public import Proofs.MatrixLinear.CoreArithmeticNs908MatrixLinearEqPart2
public import Proofs.MatrixLinear.CoreArithmeticNs908MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2542CoreArithmeticEq
public import Proofs.MatrixLinear.MatrixLinearNs712MatrixLinearLe
public import Proofs.MatrixLinear.MatrixLinearNs620MatrixLinearLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222.ConvexMeasureNs1574

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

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

theorem convex_measure_eq_lem_2650 (κ : ℝ) (b MatrixLinearNs1918 : ℕ) (θ x : ℝ) :
    IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ x = (((b : ℤ) * ⌊min (max (x / κ + MatrixLinearNs1918 + θ) 0) (2 * (MatrixLinearNs1918 : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold IsCoreArithmeticLePred414
  push_cast
  ring

theorem abs_le_of_matrix_det_lem_10 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step a = ⨆ t ∈ {t | a ≤ IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ t}, (c.step t).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  simp only [absMvpolyPolyDef_2, FilteredRingGrading.abs_le_lem_2240, CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106]

theorem convex_measure_eq_of_matrix_det_lem_2 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step a = (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [abs_le_of_matrix_det_lem_10, abs_le_of_matrix_det_lem_10]
  simp only [Set.mem_setOf_eq, convex_measure_eq_lem_2650, convex_measure_iff_lem_310 a]

theorem convex_measure_eq_of_matrix_det_lem_24 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b MatrixLinearNs1918 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step a = (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CoreArithmeticNs2542.core_arithmetic_eq_lem_8176 (convex_measure_eq_lem_4908 q) (convex_measure_eq_of_matrix_det_lem_2 c hg hκ b MatrixLinearNs1918 θ q) a

theorem convex_measure_le_of_matrix_det_lem_14 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * MatrixLinearNs1918 ≤ n) (hnq : n ≤ q) :
    coreArithmeticDef_740 q MatrixLinearNs1918 (n - 2 * MatrixLinearNs1918) (polyMatrixMatrixDef g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ)))) ≤
      (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
  have h_le_hyp_5262 : κ ≠ 0 := hκ.ne'
  have h_lt_hyp_1746 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ t → (c.step t).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤ (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step x := by
    intro t x hx
    rw [abs_le_of_matrix_det_lem_10]
    exact le_iSup₂_of_le t hx le_rfl
  have h_step_hyp_35610 : ∀ x : ℝ, x < 0 → (absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h_eq_hyp_4354 := (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).top
    simp only [CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106] at h_eq_hyp_4354
    rw [← h_eq_hyp_4354]
    exact iSup_le fun t => hxi t x (hx.le.trans (core_arithmetic_le_lem_3152 κ b MatrixLinearNs1918 θ t))
  have h_step_hyp_24042 : ∀ i ∈ matrixDef_852 MatrixLinearNs1918 b, i ≤ 2 * MatrixLinearNs1918 ∧ IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ (κ * ((i : ℝ) - MatrixLinearNs1918 - θ)) = i := by
    intro i hi
    simp only [matrixDef_852, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, core_arithmetic_eq_lem_1694⟩, rfl⟩ := hi
    have abs_eq_lem_1206 : k * b ≤ 2 * MatrixLinearNs1918 :=
      calc k * b ≤ (2 * MatrixLinearNs1918 / b) * b := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_1694
        _ ≤ 2 * MatrixLinearNs1918 := Nat.div_mul_le_self _ _
    refine ⟨abs_eq_lem_1206, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (MatrixLinearNs1918 : ℝ) := by exact_mod_cast abs_eq_lem_1206
    unfold IsCoreArithmeticLePred414
    rw [mul_div_cancel_left₀ _ h_le_hyp_5262]
    have h0 : ((k * b : ℕ) : ℝ) - MatrixLinearNs1918 - θ + MatrixLinearNs1918 + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff h_lt_hyp_1746.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ≤ (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
    show _ ≤ (convexMeasureDef_428 (0 : M.F) q ⊞₂ absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_hyp_35610 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ matrixDef_852 MatrixLinearNs1918 b, ((c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g i).map
      (matrixCoeffDef_6 ((X : K[X]) ^ (n - i)) i q) ≤ (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_le_lem_352, hri⟩ := h_step_hyp_24042 i hi
    have core_arithmetic_prop_lem_2620 : i ≤ n := norm_le_lem_352.trans hn
    have matrix_eq_zero_lem_168 := MatrixLinearNs712.matrix_linear_le_of_matrix_det_lem_32 (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) hg core_arithmetic_prop_lem_2620 hnq
    have hC := MatrixLinearNs620.matrix_linear_le_lem_2314 ((c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g i) (n - i) q
    have h_det_ne_zero_hyp_60 : (convexMeasureDef_428 (0 : M.F) q).step (n : ℝ) ≤ (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (convexMeasureDef_428 (0 : M.F) q).anti (by push_cast [core_arithmetic_prop_lem_2620]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓ (convexMeasureDef_428 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ) := by
      show _ ≤ (convexMeasureDef_428 (0 : M.F) q ⊞₂ absMvpolyPolyDef_2 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)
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


theorem convex_measure_le_lem_3654 {L : Type*} [CoreArithmeticExtendNs4 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ ConvexMeasureNs2062.convexMeasureDef_34 Z Y := by
  have m := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := ConvexMeasureNs2062.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := ConvexMeasureNs2062.strict.monotone inf_le_left
  unfold ConvexMeasureNs2062.convexMeasureDef_34
  linarith

theorem convex_measure_eq_lem_2702 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222.ConvexMeasureNs1574

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 MeasureTheory ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

open ConvexMeasureNs1574 in
theorem convex_measure_le_of_matrix_det_lem_4 (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    {z : M.F} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) {q : ℕ} (hq : 2 * MatrixLinearNs1918 ≤ q) :
    ((q : ℝ) - (2 * MatrixLinearNs1918 : ℕ)) * matrixDef_506 g MatrixLinearNs1918 b (matrixDef_394 c κ MatrixLinearNs1918 θ) z ≤
      √(q : ℝ) * dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q) := by
  show ((q : ℝ) - (2 * MatrixLinearNs1918 : ℕ)) * matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤ _
  classical
  have h_step_hyp_24042 : ∀ n : ℕ, 2 * MatrixLinearNs1918 ≤ n → n ≤ q →
      matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := convex_measure_le_lem_3654 (Z := (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ))
      (convex_measure_le_of_matrix_det_lem_14 c hg hκ hb θ hn hnq)
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920] at h
    have hc := matrix_linear_eq_lem_5808 (M := M) (k := n - 2 * MatrixLinearNs1918) (q := q) (by omega)
      (polyMatrixMatrixDef g MatrixLinearNs1918 b fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) (matrixDef_52 z MatrixLinearNs1918)
    rw [← matrix_linear_eq_lem_314 hz hn hnq] at hc
    unfold matrixDef_506
    linarith
  have hint := FilteredRingGrading.integrable_integral_le_lem_10 (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step a) =
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [matrix_linear_eq_lem_8556 hz q a, convex_measure_eq_of_matrix_det_lem_24 c hg hκ b MatrixLinearNs1918 θ q a, hc, Int.cast_natCast]
  have h_step_hyp_22144 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step a) =
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step a) :=
    fun a => sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * MatrixLinearNs1918) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (convex_measure_eq_lem_2702 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * MatrixLinearNs1918) q,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) ≤
        ∫ a, ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_step_hyp_22144 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * MatrixLinearNs1918) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * MatrixLinearNs1918 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((q : ℝ) - (2 * MatrixLinearNs1918 : ℕ)) * matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * MatrixLinearNs1918) q,
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_step_hyp_24042 n (by omega) hn.2
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (M.Sub (Fin q)) = q := by
    rw [ConvexMeasureNs826.card_lt_lem_30, hM]
    simp
  calc _ ≤ _ := polynomial_rings_le_of_mvpoly_poly_lem_152
    _ ≤ _ := hsum
    _ ≤ √(PlacedTensorLiouville.mass_2 (M.Sub (Fin q))) * dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (matrixDetDef_10 c g hg hκ b MatrixLinearNs1918 θ q) := hint.2
    _ = _ := by rw [h_sum_hyp_258]

end ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222
