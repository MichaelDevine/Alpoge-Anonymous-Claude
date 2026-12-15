module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasure846Part2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs506

private theorem convex_measure_eq_lem_244 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem exp_lt_lem_30 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem combinatorics_graph_le_lem_722 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem convex_measure_le_lem_2562 (s : Sc) (n C₀ k : ℕ) : s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem convex_measure_eq_lem_6230 {s : Sc} {n C₀ p : ℕ} (h : CombinatoricsGraphNs s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.rho (2 * a)) = s.coreArithmeticDef_1504 a * s.lam := by
  have ht : 0 < s.t := by linarith [h.prop_fld_270]
  rw [(h.convex_measure_le_lem_3906 _).2, Sc.coreArithmeticDef_1504, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.tendsto_eventually_lem_46).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem zmod_lt_lem_32 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → W.M.F), PolynomialRingsNs1658 T j δ yo →
    ConvexMeasureNs2114 T s j δ (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo →
    ConvexMeasureNs742 T j (10 * δ + 1) (2 * s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [convex_measure_le_lem_3576 n h₀, zmod_le_lem_88 n (by omega : 1 ≤ C₀)]
    with s hN h_eq_hyp_5914 p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.log_card_zmod_le_lem_6 (combinatorics_graph_le_lem_722 n j)
  have submoduleDef_50 : ∀ Y : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j)), MatrixLinearNs1134 Y → ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n),
      MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (h_eq_hyp_5914 _ Y (by rw [exp_lt_lem_30 n j]; exact convex_measure_le_lem_2562 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, submoduleDef_44, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)))
      (Z := fun _ : towerBound => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_step_hyp_9118, h_step_hyp_53114⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) submoduleDef_44.1
    exact dist_nonneg.trans (hS.up E' E (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_9118 submoduleDef_44 h_step_hyp_53114))
  have hm : (2 * s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1) : ℝ) / s.matrix_linear_le_lem_4 n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.combinatorics_graph_le_lem_12 (Nat.cast_pos.2 (by have := s.convex_measure_le_lem_1610 n C₀ (ex n j); omega))
      (by rw [convex_measure_eq_lem_244 hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (convex_measure_le_of_abs_zmod_lem_4 h hj hq hS hP submoduleDef_50 hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (convex_measure_le_of_zmod_lem_158 h hj hq hS hP submoduleDef_50 (by rw [exp_lt_lem_30 n j]; exact h.convex_measure_le_lem_3118 _) hu).trans
    (by linarith)

theorem zmod_eventually_lem_8 (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1)
    [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ (yo : (towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) → W.M.F)
    (X : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1))) (X' : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1))),
    PolynomialRingsNs1658 T j (s.coreArithmeticDef_1504 a * s.lam) yo →
    ConvexMeasureNs742 T j (s.coreArithmeticDef_1504 a * s.lam) (2 * s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) yo →
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X X') →
    let v := absDef_484 X' (s.rho r • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')))
    norm_integral_eq_of_measurable_lem (absDef_564 v) ≤ s.coreArithmeticDef_1504 a * s.lam →
    ∃ yh, CoreArithmeticNs2922 T j (s.coreArithmeticDef_1504 a' * s.lam) yh ∧
      ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 X') → dist v (yh E) ≤ s.coreArithmeticDef_1504 a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [convex_measure_le_lem_3576 n h₀, zmod_le_lem_88 n (by omega : 1 ≤ C₀), convex_measure_eventually_lem_116 10 r (a' + 1),
    convex_measure_eventually_lem_116 30 (2 * r + 1) r, convex_measure_eventually_lem_116 5 0 a', convex_measure_lt_lem_288, convex_measure_eventually_lem_138 (r + (2 * r + 1) + 1)]
    with s hN h_eq_hyp_5914 artin_galois_ne_zero_lem_828 h_step_hyp_15774 matrix_linear_eq_lem_8308 anti h1 p W _ T j hj yo X X' hS hP hu v core_arithmetic_eq_lem_15176
  have h := hN p
  have ht : 0 < s.t := by linarith [h.prop_fld_270]
  have hl : 0 < s.lam := h.tendsto_eventually_lem_46
  have hρ := (h.convex_measure_le_lem_3906 r).2
  have matrix_linear_eq_lem_13958 : s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) ≤ s.coreArithmeticDef_1504 (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.rho r : ℝ) * (s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.coreArithmeticDef_1504 (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_13958 (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right artin_galois_ne_zero_lem_828 hl.le]
  have e₂ : √(2 * (3 * (s.rho r : ℝ) * s.lam * s.t) *
      (5 * ((s.rho r : ℝ) * (s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.coreArithmeticDef_1504 (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.coreArithmeticDef_1504 (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.coreArithmeticDef_1504 r * s.lam ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_15774 (sq_nonneg _)
      _ = _ := by rw [hr, Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504]; ring
  have e₃ : √(s.lam ^ 2 / s.rho r) ≤ s.coreArithmeticDef_1504 (a' + 1) * s.lam := (hr ▸ convex_measure_eq_lem_6230 h _).le
  have fin : 5 * (s.coreArithmeticDef_1504 (a' + 1) * s.lam) ≤ s.coreArithmeticDef_1504 a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at matrix_linear_eq_lem_8308; nlinarith
  obtain ⟨h_step_hyp_17554, h_step_hyp_35458, -⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨E₀, h_step_hyp_30172, h_step_hyp_17668⟩ := (h_eq_hyp_5914 _ X' (convex_measure_le_lem_2562 s n C₀ _) h_step_hyp_35458).2 p
  obtain ⟨yh, hm, hd⟩ := primeCardDef h hj (h.log_card_zmod_le_lem_6 (combinatorics_graph_le_lem_722 n j)) (h.convex_measure_le_lem_3118 _) (h.convex_measure_le_lem_326 _)
    (h.convex_measure_le_lem_3906 r).1 h1 e₁ e₂ e₃ hS hP hu h_step_hyp_30172 h_step_hyp_17668 core_arithmetic_eq_lem_15176
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem zmod_eventually_lem_6 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1)
    [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ (X' : towerBound → ZMod (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1))) (V : towerBound → ℤ),
    MatrixLinearNs1134 X' → Indep X' V → ArtinGaloisNs1154 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1))) →
    ∃ E₀, ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 X') ∧ ∀ E, ConvexMeasureNs1482 s E V →
      dist (absDef_484 V (s.rho r • T.q j E₀ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X' V))) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) ≤
        s.coreArithmeticDef_1504 a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [convex_measure_le_lem_3576 n h₀, zmod_le_lem_88 n (by omega : 1 ≤ C₀), convex_measure_le_lem_3816 1 (2 * (a' + 1)),
    convex_measure_eventually_lem_138 (a' + 1), convex_measure_eventually_lem_116 4 0 a'] with s hN h_eq_hyp_5914 hl h1 matrix_linear_eq_lem_662 p W _ T j hj X' V h_step_hyp_35458 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.convex_measure_le_lem_326 (ex n (j + 1)), h.convex_measure_le_lem_4378,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have matrix_linear_iff_lem_194 : (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1)) : ℝ) / s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.combinatorics_graph_le_lem_12 (Nat.cast_pos.2 (by have := s.convex_measure_le_lem_1610 n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.combinatorics_graph_le_lem_480] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, h_step_hyp_52420, h_step_hyp_90⟩ := (h_eq_hyp_5914 _ X' (convex_measure_le_lem_2562 s n C₀ _) h_step_hyp_35458).2 p
  obtain ⟨L₀, h_step_hyp_59308, h_step_hyp_5094⟩ := hV.2 p
  obtain ⟨E₀, h_step_hyp_40588, hd⟩ := zmod_exists_lem_60 h (T := T) hj (h.log_le_fld_42 _ (combinatorics_graph_le_lem_722 n (j + 1))) (h.convex_measure_le_lem_3118 _)
    (by exact_mod_cast hP) (h.convex_measure_le_lem_3906 _).1 (by rw [(h.convex_measure_le_lem_3906 _).2]; linarith) h_step_hyp_35458 hi hm
    matrix_linear_iff_lem_194 h_step_hyp_52420 h_step_hyp_90 h_step_hyp_59308 h_step_hyp_5094
  refine ⟨E₀, h_step_hyp_40588, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at matrix_linear_eq_lem_662
  rw [convex_measure_eq_lem_6230 h]
  nlinarith [h.tendsto_eventually_lem_46]

theorem zmod_prop_lem_46 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (x x' : (towerBound → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : towerBound → ℤ) (Q : ℤ)
    (E' : towerBound → ZMod ((p.1 : ℕ) ^ n)),
    ConvexMeasureStruct116 x → ConvexMeasureStruct116 x' → Le x (IsMvpolyPolyIdealEqZeroPred12 W) → Le x' (IsMvpolyPolyIdealEqZeroPred12 W) → Loc X → Loc Y →
    ArtinGaloisNs1154 s n C₀ (fun ω => X ω + Q * Y ω) →
    MatrixLinearNs1134 E' → Indep E' (fun ω => X ω + Q * Y ω) → card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_3576 n h₀, convex_measure_eventually_lem_58 (c + 1), convex_measure_eventually_lem_106 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ h_eq_hyp_5914 h_step_hyp_9118 hi h_step_hyp_42814
  have h := hN p
  obtain ⟨L₀, h_step_hyp_59308, h_step_hyp_5094⟩ := h_eq_hyp_5914.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := matrixDef_316 h hx hx' le h_step_hyp_59308 h_step_hyp_5094 h_step_hyp_9118 hi h_step_hyp_42814
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (sqrt_le_lem_72 s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.prop_fld_270, h.convex_measure_le_lem_2478] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
