import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart5
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart25
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.MatrixLinearNs370Zmod46Part2
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureNs30Part2
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076Part2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
        ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) x (y : A.M.F) (L : towerBound → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (IsMvpolyPolyIdealEqZeroPred12 (𝒮 p).W)) → s.CoreArithmeticNs2686 n C₀ ≤ z → ConvexMeasureNs40 s.J z L →
        IsRat d y ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + 1) D →
    Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e y x L → ς ≤ ε → e + s.convexMeasureDef_126 1 ≤ ε → Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 x z ε D := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_ne_lem_106 (A := A) (n := n) h₀ 1
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega)]
    with s sum_ne_zero_of_abs_lem submoduleDef_50 𝒮 x y L z ς e ε D hx hz hL hy hl h_le_hyp_12106 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (sum_ne_zero_of_abs_lem 𝒮 ς e _ x _ L' hx (submoduleDef_50 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.core_arithmetic_eq_lem_236 g)).mono h_le_hyp_12106 he⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_162 (C₁ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)]
        (h_le_hyp_4588 : 30 * C₁ + 79 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : towerBound → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.CoreArithmeticNs2686 n C₀ ≤ z →
        ConvexMeasureNs40 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (ConvexMeasureNs2124 ς fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4 (u p)) ≤ e) →
    (∀ p E, ConvexMeasureNs1482 s E L → dist (absDef_484 L (u p)) ((𝒮 p).T.PolynomialRingsNs2238 j α E) ≤ s.convexMeasureDef_126 1) →
    ς + s.convexMeasureDef_126 1 ≤ ε → e + 4 * s.convexMeasureDef_126 1 ≤ ε → ε ≤ 1 / 2 →
    Arithmetic2.ConvexMeasureBoxNs.IsZmodPropPred26 d 𝒮 (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_step_hyp_24334, h_step_hyp_27034⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_98 (n := n) hA h₀ (C₁ + 1)
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_step_hyp_27034,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_458 (n := n) hA h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_14 (n := n) hA h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 n 0 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s h_step_hyp_27034 h_step_hyp_26082 matrix_linear_mem_lem_1702 submoduleDef_50 ⟨_, coreArithmeticDef_1504, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_finrank_le_lem_62 hD
        sum_ne_zero_of_abs_lem hu h_le_hyp_12106 he hε
  clear h_le_hyp_4588 h_step_hyp_24334
  have convexMeasureDef_126 : s.convexMeasureDef_126 (C₁ + 1) ≤ s.convexMeasureDef_126 1 := anti (by omega)
  have hw₀ : 0 ≤ absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := by linarith [hw.prop_fld_1486, hw.pos]
  obtain ⟨w', h_step_hyp_37330, -, h_step_hyp_26672⟩ := h_step_hyp_27034 𝒮 L w _ D u hL.core_arithmetic_eq_lem_236 log_height_finrank_le_lem_62 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (ς + s.convexMeasureDef_126 1) (e + 2 * s.convexMeasureDef_126 1) w' (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) L :=
    (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 h_step_hyp_26672).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).prime_iff_lem_38] at h₃
      linarith [dist_triangle (A.primeDef_126 p.1 w') ((𝒮 p).convexMeasureDef_4 (absDef_484 L (u p)))
          ((𝒮 p).convexMeasureDef_4 ((𝒮 p).T.PolynomialRingsNs2238 j α E))]
  have unit : √(n * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ 1 := by
    have h₁ : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 1 ≤ 1 := by simpa [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504] using coreArithmeticDef_1504 (Nat.zero_le 1)
    have h₂ : n * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ n * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 2 := by gcongr; exact hw.core_arithmetic_le_lem_3084
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_step_hyp_26082 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.core_arithmetic_le_of_zmod_lem_14 j hj α hα E hE).1,
    (convex_measure_le_lem_390 _ hj hα hw₀ hE).trans unit,
        ((convex_measure_lt_lem_284 _ hj hα).coreArithmeticDef_824 E hE).integrable_integral_eq_of_tendsto_lem⟩) (submoduleDef_50 z L hz hL) (by linarith)
    (by linarith [pos 1]) h_step_hyp_37330 lift
  exact matrix_linear_mem_lem_1702 𝒮 _ y L z _ _ ε _ (fun p => ⟨(convex_measure_lt_lem_284 _ hj hα).eqv, convex_measure_le_lem_1298 _ hj hα⟩) hz hL hy hlift h_le_hyp_12106
      (by linarith)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
