module

public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart13
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem convex_measure_prop_lem_1076 {s : Sc} {𝒮 : ConvexMeasureNs1988 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : IsZmodPropPred26 d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : IsZmodPropPred26 d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem log_le_lem_674 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ IsLogExpEventuallyPred z ∧ z / 2 - 1 ≤ Real.log (IsLogExpEventuallyPred z) ∧ Real.log (IsLogExpEventuallyPred z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ IsLogExpEventuallyPred z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < IsLogExpEventuallyPred z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem convex_measure_le_lem_14 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) x (y : A.M.F) (L : towerBound → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W)) → s.CoreArithmeticNs2686 n C₀ ≤ z →
    ConvexMeasureNs40 s.J z L → IsRat d y (s.t + 1) D → ConvexMeasureNs256 𝒮 ς e y x L → ς ≤ ε → e + s.convexMeasureDef_126 1 ≤ ε →
    IsZmodPropPred26 d 𝒮 x z ε D := by
  filter_upwards [ConvexMeasureNs40.submoduleDef_50 n (C₀ := C₀) (by omega), convex_measure_ne_lem_106 (A := A) (n := n) h₀ 1]
    with s submoduleDef_50 sum_ne_zero_of_abs_lem 𝒮 x y L z ς e ε D hx hz hL hy lift h_le_hyp_12106 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (sum_ne_zero_of_abs_lem 𝒮 ς e _ x _ L' hx (submoduleDef_50 z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.core_arithmetic_eq_lem_236 g)).mono h_le_hyp_12106 he⟩

theorem convex_measure_eventually_lem_162 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : towerBound → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (ConvexMeasureNs2124 ς fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (u p)) ≤ e) →
    (∀ p E, ConvexMeasureNs1482 s E L → dist (absDef_484 L (u p)) ((𝒮 p).T.PolynomialRingsNs2238 j α E) ≤ s.convexMeasureDef_126 1) →
    ς + s.convexMeasureDef_126 1 ≤ ε → e + 4 * s.convexMeasureDef_126 1 ≤ ε → ε ≤ 1 / 2 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := convex_measure_eventually_lem_98 (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_exists_lem_458 (n := n) hA h₀ 1, convex_measure_le_lem_14 (n := n) hA h₀,
    ConvexMeasureNs40.submoduleDef_50 n (C₀ := C₀) (by omega), convex_measure_lt_lem_288, convex_measure_eventually_lem_46 1, convex_measure_le_lem_3912, convex_measure_eventually_lem_10 (n + 1)]
    with s proj clip move submoduleDef_50 ⟨_, _, tpos, anti⟩ hl coreArithmeticDef_804 ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      sum_ne_zero_of_abs_lem hpr h_le_hyp_12106 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.core_arithmetic_eq_lem_236 hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.convexMeasureDef_126 (C₁ + 1) ≤ s.convexMeasureDef_126 1 := anti (by omega)
  have lift : ConvexMeasureNs256 𝒮 (ς + s.convexMeasureDef_126 (C₁ + 1)) (e + s.convexMeasureDef_126 (C₁ + 1) + s.convexMeasureDef_126 1) w'
      (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) L := ConvexMeasureNs2124.mono (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).prime_iff_lem_38] at h₃
    linarith [dist_triangle (A.primeDef_126 p.1 w') ((𝒮 p).convexMeasureDef_4 (absDef_484 L (u p)))
      ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j α E))]
  have one : √(n * absDef_16 s.IsConvexMeasureLePred) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left coreArithmeticDef_804.core_arithmetic_le_lem_3084 n.cast_nonneg).trans this)
  obtain ⟨y, hy, artin_galois_eq_lem_3756⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).1,
    (convex_measure_le_lem_390 _ hj hα (by linarith [coreArithmeticDef_804.prop_fld_1486, coreArithmeticDef_804.pos]) hE).trans one,
    ((convex_measure_lt_lem_284 _ hj hα).coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) (submoduleDef_50 z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(convex_measure_lt_lem_284 _ hj hα).eqv, convex_measure_le_lem_1298 _ hj hα⟩) hz hL hy artin_galois_eq_lem_3756
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem convex_measure_eventually_lem_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) (z / 2 + s.CoreArithmeticNs2686 n C₀) ε₁ D₁ →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k + s.coreArithmeticDef_1504 (κ + 5))
      (D₁ + D₂ + s.MatrixLinearNs108 * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := log_eventually_lem_32 hA h₀ C₁ κ
  obtain ⟨C₃, diff_eq_of_diff_on_lem_6⟩ := convex_measure_eventually_lem_162 (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, diff_eq_of_diff_on_lem_6, log_ne_lem n (C₀ := C₀) (by omega), zmod_prop_lem_46 n h₀ 1,
    ConvexMeasureNs40.submoduleDef_50 n (C₀ := C₀) (by omega), convex_measure_le_lem_4168 hn κ, convex_measure_le_lem_3912, convex_measure_le_lem_2142, convex_measure_le_lem_2676, convex_measure_lt_lem_288,
    convex_measure_le_lem_2824 16 (κ + 5), convex_measure_eventually_lem_10 4, convex_measure_le_lem_3816 2 κ, convex_measure_eventually_lem_46 2, convex_measure_le_lem_3066 (2 * C₁) 1, convex_measure_le_lem_3066 2 C₂, convex_measure_eventually_lem_42 4,
    convex_measure_le_lem_2348 n (C₀ := C₀) (by omega)]
    with s fibre diff_eq_of_diff_on_lem_6 vars loc submoduleDef_50 ⟨b₁, _, _⟩ coreArithmeticDef_804 h_step_hyp_14074 sl ⟨_, _, h_step_hyp_53266, _⟩ h_step_hyp_26962 ht hlt hl hJC hJ2
      matrix_eq_zero_lem_168 h_step_hyp_62018 𝒮 j k hj hk core_arithmetic_eq_lem_17526 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h_step_hyp_26704 h_step_hyp_37020 hε h_le_hyp_11480 h_le_hyp_440
  have h_step_hyp_21172 : 0 ≤ z := by linarith [h_step_hyp_62018.1]
  obtain ⟨h_step_hyp_9322, -, h_log_le_hyp_132⟩ := log_le_lem_674 h_step_hyp_21172
  have h_log_hyp_64 : 0 ≤ Real.log (IsLogExpEventuallyPred z) := Real.log_nonneg (by exact_mod_cast h_step_hyp_9322)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := convex_measure_exists_lem_64 (2 * ⌊Real.exp (z - Real.log (IsLogExpEventuallyPred z))⌋₊ + 1)
    {expDef_64 (z / 2 + s.CoreArithmeticNs2686 n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have core_arithmetic_eq_lem_17984 := exp_abs_le_lem_14 (J := s.J) (z := z / 2 + s.CoreArithmeticNs2686 n C₀) (by linarith) (by linarith) 0
  have sY := exp_abs_le_lem_14 (J := s.J) (z := z - Real.log (IsLogExpEventuallyPred z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := h_step_hyp_26704 _ core_arithmetic_eq_lem_17984
  obtain ⟨y₂, r₂, l₂⟩ := h_step_hyp_37020 _ sY
  generalize expDef (z / 2 + s.CoreArithmeticNs2686 n C₀) 0 = X at *
  generalize expDef (z - Real.log (IsLogExpEventuallyPred z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (coreArithmeticDef_22 k v) (by
    rw [coreArithmeticDef_22, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (core_arithmetic_eq_lem_17526.trans hlt))
  choose E' h_step_hyp_9118 h_step_hyp_53114 h_step_hyp_42814 using hat
  choose E₁ E₂ u₁₂ sum_ne_zero_of_abs_lem proj using fun p : PolynomialRingsNs922 C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k))
    ((𝒮 p).T.PolynomialRingsNs2238 j (1 / k)) _ _ _ (E' p) (convex_measure_lt_lem_284 _ hj hα₁) (convex_measure_lt_lem_284 _ hj hk₁) (convex_measure_le_lem_1298 _ hj hα₁)
    (convex_measure_le_lem_1298 _ hj hk₁) core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236 sY.core_arithmetic_eq_lem_236 (submoduleDef_50 z _ (by linarith) hL) (h_step_hyp_9118 p) (h_step_hyp_53114 p) (h_step_hyp_42814 p)
  let U : ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236, sY.core_arithmetic_eq_lem_236, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => convex_measure_prop_of_zmod_lem_120 (by linarith) (u₁₂ p) (sum_ne_zero_of_abs_lem p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (IsLogExpEventuallyPred z) α ε₁ ε₂ D₁ D₂ U hj hk core_arithmetic_eq_lem_17526 h_step_hyp_9322 (by linarith) hα hα'
    hε h_le_hyp_11480 h_le_hyp_440
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k := by have := coreArithmeticDef_804.pos; positivity
  have matrix_linear_lt_lem_352 : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [coreArithmeticDef_804.small, coreArithmeticDef_804.pos, h_step_hyp_14074.2, Real.sqrt_nonneg (absDef_16 s.IsConvexMeasureLePred)]
  have matrix_linear_eq_lem_4016 : s.coreArithmeticDef_1504 (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans matrix_linear_lt_lem_352
  have hD : D₁ + D₂ + s.MatrixLinearNs108 * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.MatrixLinearNs108 ≤ s.lam from sl.2) (show Real.log (IsLogExpEventuallyPred z) ≤ C₁ * s.J by
      linarith) h_log_hyp_64 (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change ConvexMeasureNs2124 _ (fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k)
    (mvpolyPolyDef_42 (E₁ p) (E₂ p) (IsLogExpEventuallyPred z)) ⊞₂ (𝒮 p).T.PolynomialRingsNs2238 j (1 / k) (E₂ p))) ≤ _) at red
  have h_le_hyp_8720 := diff_eq_of_diff_on_lem_6 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1)
    (ε₁ + ε₂ + 12 * s.convexMeasureDef_126 1 + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k)
    (ε₁ + ε₂ + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k + s.coreArithmeticDef_1504 (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [h_step_hyp_26962, h_step_hyp_53266 1, hN]) (by linarith only [h_step_hyp_26962, hN])
    (by linarith only [hε₀, hN', matrix_linear_eq_lem_4016])
  exact convex_measure_prop_lem_1076 h_le_hyp_8720 le_rfl (by linarith [convex_measure_le_lem hl C₂ C₃])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
