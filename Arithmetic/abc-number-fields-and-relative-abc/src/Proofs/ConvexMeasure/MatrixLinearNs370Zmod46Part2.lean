import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
import Proofs.ConvexMeasure.ConvexMeasureNs506ZmodExistsAbsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasure846
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart25

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs506
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_46 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) :
        ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (x x' : (towerBound → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : towerBound → ℤ) (Q : ℤ)
    (E' : towerBound → ZMod ((p.1 : ℕ) ^ n)),
    ConvexMeasureStruct116 x → ConvexMeasureStruct116 x' → Le x (IsMvpolyPolyIdealEqZeroPred12 W) → Le x' (IsMvpolyPolyIdealEqZeroPred12 W) → Loc X → Loc Y →
            ArtinGaloisNs1154 s n C₀ (fun ω => X ω + Q * Y ω) →
    MatrixLinearNs1134 E' → Indep E' (fun ω => X ω + Q * Y ω) → card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3576 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_58 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 8 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ submoduleDef_50 h_step_hyp_9118 hi h_step_hyp_42814
  clear h_le_hyp_4588
  obtain ⟨L₀, h_step_hyp_59308, h_step_hyp_5094⟩ := submoduleDef_50.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_of_zmod_lem_6 (num p) hx hx' le h_step_hyp_59308 h_step_hyp_5094 h_step_hyp_9118 hi h_step_hyp_42814
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (sqrt_le_lem_72 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end PlacedTensorLiouville.MatrixLinearNs370
