module
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart13
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart28
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart8
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076Part5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) x (y : A.M.F) (L : towerBound → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W)) → s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L → IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D →
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x L → ς ≤ ε → e + s.convexMeasureDef_126 1 ≤ ε → Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε D := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_ne_lem_106 (A := A) (n := n) h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega)]
    with s sum_ne_zero_of_abs_lem submoduleDef_50 𝒮 x y L z ς e ε D hx hz hL hy hl h_le_hyp_12106 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (sum_ne_zero_of_abs_lem 𝒮 ς e _ x _ L' hx (submoduleDef_50 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.core_arithmetic_eq_lem_236 g)).mono h_le_hyp_12106 he⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_162 (C₁ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 30 * C₁ + 79 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : towerBound → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (ConvexMeasureNs2124 ς fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (u p)) ≤ e) →
    (∀ p E, ConvexMeasureNs1482 s E L → dist (absDef_484 L (u p)) ((𝒮 p).T.PolynomialRingsNs2238 j α E) ≤ s.convexMeasureDef_126 1) →
    ς + s.convexMeasureDef_126 1 ≤ ε → e + 4 * s.convexMeasureDef_126 1 ≤ ε → ε ≤ 1 / 2 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_step_hyp_24334, h_step_hyp_27034⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (C₁ + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_step_hyp_27034,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_458 (n := n) hA h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14 (n := n) hA h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 n 0 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s h_step_hyp_27034 h_step_hyp_26082 matrix_linear_mem_lem_1702 submoduleDef_50 ⟨_, coreArithmeticDef_1504, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_finrank_le_lem_62 hD sum_ne_zero_of_abs_lem hu h_le_hyp_12106 he hε
  clear h_le_hyp_4588 h_step_hyp_24334
  have convexMeasureDef_126 : s.convexMeasureDef_126 (C₁ + 1) ≤ s.convexMeasureDef_126 1 := anti (by omega)
  have hw₀ : 0 ≤ absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := by linarith [hw.prop_fld_1486, hw.pos]
  obtain ⟨w', h_step_hyp_37330, -, h_step_hyp_26672⟩ := h_step_hyp_27034 𝒮 L w _ D u hL.core_arithmetic_eq_lem_236 log_height_finrank_le_lem_62 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (ς + s.convexMeasureDef_126 1) (e + 2 * s.convexMeasureDef_126 1) w' (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) L :=
    (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 h_step_hyp_26672).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).prime_iff_lem_38] at h₃
      linarith [dist_triangle (A.primeDef_126 p.1 w') ((𝒮 p).convexMeasureDef_4 (absDef_484 L (u p))) ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j α E))]
  have unit : √(n * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ 1 := by
    have h₁ : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 1 ≤ 1 := by simpa [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504] using coreArithmeticDef_1504 (Nat.zero_le 1)
    have h₂ : n * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ n * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 2 := by gcongr; exact hw.core_arithmetic_le_lem_3084
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_step_hyp_26082 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).1,
    (convex_measure_le_lem_390 _ hj hα hw₀ hE).trans unit, ((convex_measure_lt_lem_284 _ hj hα).coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) (submoduleDef_50 z L hz hL) (by linarith)
    (by linarith [pos 1]) h_step_hyp_37330 lift
  exact matrix_linear_mem_lem_1702 𝒮 _ y L z _ _ ε _ (fun p => ⟨(convex_measure_lt_lem_284 _ hj hα).eqv, convex_measure_le_lem_1298 _ hj hα⟩) hz hL hy hlift h_le_hyp_12106 (by linarith)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_2 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_2918 : κ + 6 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.CoreArithmeticNs2686 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) (z / 2 + s.CoreArithmeticNs2686 n C₀) ε₁ D₁ →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (IsLogExpEventuallyPred z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5))
      (D₁ + D₂ + (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * Real.log (IsLogExpEventuallyPred z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, h_step_hyp_24334, h_step_hyp_26934⟩ := Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_32 (n := n) hA h₀ C₁ κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨c₂, h_step_hyp_6592, h_eq_hyp_310⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_162 (n := n) hA h₀ 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [h_step_hyp_26934,
    h_eq_hyp_310,
    Arithmetic2.ConvexMeasureBoxNs.log_ne_lem n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_46 n h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4168 (n := n) hn κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2142,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 16 (κ + 5) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 κ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 c₁ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 (2 * C₁) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1788 C₁) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 8 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_312 h₀]
    with s h_step_hyp_26934 h_eq_hyp_310 h_ne_zero_hyp_400 hloc submoduleDef_50 ⟨hΔ, _⟩ ⟨sum_le_lem_506, _⟩ ⟨_, h_step_hyp_14074⟩ hw ⟨_, slope⟩ hti ⟨_, coreArithmeticDef_1504, pos, _⟩ hκ hc₁ hC₁
      ⟨_, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ ht h_le_hyp_10786 𝒮 j k hj hk core_arithmetic_eq_lem_17526 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε h_le_hyp_11480 h_le_hyp_440
  clear h_le_hyp_2918 h_step_hyp_24334 h_step_hyp_6592
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_eq_zero_lem_168 : 8 ≤ s.J := ht.trans (core_arithmetic_prop_lem_1342.trans h_le_hyp_4776)
  obtain ⟨hQ, -, diff_on_diff_exists_lem_8⟩ := log_le_lem_674 (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have core_arithmetic_eq_lem_17984 := exp_abs_le_lem_14 (J := s.J) (z := z / 2 + s.CoreArithmeticNs2686 n C₀) (by linarith) (by linarith) 0
  have sY := exp_abs_le_lem_14 (J := s.J) (z := z - Real.log (IsLogExpEventuallyPred z)) (by linarith) (by linarith) 1
  obtain ⟨polynomialRingsDef_94, hg, h_exp_le_hyp_114⟩ := h_ne_zero_hyp_400 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (coreArithmeticDef_22 k v) (by
    simpa [coreArithmeticDef_22] using (Nat.cast_le.2 v.2.le).trans (core_arithmetic_eq_lem_17526.trans hκ))
  choose E' h_exp_le_hyp_114 using h_exp_le_hyp_114
  choose E₁ E₂ deriv_norm_eventually_lem sum_ne_zero_of_abs_lem hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k)) ((𝒮 p).T.PolynomialRingsNs2238 j (1 / k)) _ _
    (IsLogExpEventuallyPred z) (E' p) (convex_measure_lt_lem_284 _ hj m₁) (convex_measure_lt_lem_284 _ hj m₂) (convex_measure_le_lem_1298 _ hj m₁) (convex_measure_le_lem_1298 _ hj m₂) core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236 sY.core_arithmetic_eq_lem_236
    (submoduleDef_50 z _ (by linarith) polynomialRingsDef_94) (h_exp_le_hyp_114 p).1 (h_exp_le_hyp_114 p).2.1 (h_exp_le_hyp_114 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ core_arithmetic_eq_lem_17984
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, log_height_finrank_le_lem_62, h_step_hyp_26672⟩ := h_step_hyp_26934 𝒮 j k (IsLogExpEventuallyPred z) α ε₁ ε₂ D₁ D₂ ⟨_, _, core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236, sY.core_arithmetic_eq_lem_236, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    deriv_norm_eventually_lem, fun p v => convex_measure_prop_of_zmod_lem_120 (by linarith) (deriv_norm_eventually_lem p) (sum_ne_zero_of_abs_lem p) (hg v)⟩ hj hk core_arithmetic_eq_lem_17526 hQ (by linarith) hα hα' hε h_le_hyp_11480 h_le_hyp_440
  have hw₁ : 0 ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k := by have := hw.pos; positivity
  refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 (h_eq_hyp_310 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) polynomialRingsDef_94 log_height_finrank_le_lem_62 ?_ h_step_hyp_26672 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [convex_measure_le_lem (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * Real.log (IsLogExpEventuallyPred z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by simpa [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504] using coreArithmeticDef_1504 (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (convex_measure_ne_lem_22 l₁ h_le_hyp_10786) (convex_measure_ne_lem_22 l₂ h_le_hyp_10786))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, h_step_hyp_14074.trans inv, by linarith]
    linarith
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
