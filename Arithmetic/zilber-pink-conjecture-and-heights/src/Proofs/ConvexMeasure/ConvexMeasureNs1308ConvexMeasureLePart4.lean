module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart30
public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart5
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart12

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
section
variable {K : Type} [Field K] [Infinite K] {W : ConvexMeasureNs210 K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_644 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 0 < s.convexMeasureDef_126 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.convexMeasureDef_126 16 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 4 21 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hl matrix_eq_zero_lem_168
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.convexMeasureDef_126; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.convexMeasureDef_126 16 := by rw [Sc.convexMeasureDef_126, inv_pow]; field_simp; ring
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2000 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {K : Type} [Field K] [Infinite K] (W : ConvexMeasureNs210 K) [W.IsDense]
    (L : ConvexMeasureNs832 W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : towerBound → Δ)
    (z : ι → W.M.F) (h_poly_hyp_58 : FilteredRingGrading L.S), CoreArithmeticNs48 ν s.J⁻¹ → (∀ i, ConvexMeasureConeNs2 Z (z i) ∧ ConvexMeasureExactNs (z i) (s.lam ^ 5) ∧ norm_integral_eq_of_measurable_lem (z i) ≤ m) →
    L.ConvexMeasureNs24 ν (s.convexMeasureDef_126 16) z h_poly_hyp_58 → ConvexMeasureExactNs h_poly_hyp_58 (s.lam ^ 5) →
    CombinatoricsGraphNs2 L ν (s.convexMeasureDef_126 16) (s.lam ^ 5) (s.convexMeasureDef_126 17) (20 * √(m + 1)) Z z (L.artin_galois_eventually_lem_124 0 h_poly_hyp_58) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.split 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_644,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s hs ⟨val_fld_2606, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z h_poly_hyp_58 hν hz h₀ r₀
    Γ _ E x wittSubspaceDef_1026 x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 hg
  have hm : 0 ≤ m := (convex_measure_eq_zero_lem_728 _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, ConvexMeasureExactNs (wittSubspaceDef_1026 i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.core_arithmetic_exists_of_closed_abs_lem hν val_fld_2606 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x wittSubspaceDef_1026 z x₀ 0 χ h_poly_hyp_58 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg sum_ne_zero_of_abs_lem convex_measure_le_lem_3234 h₀ r₀ h r
  have close' : dist (L.artin_galois_eventually_lem_124 0 ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 0 h_poly_hyp_58) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := convex_measure_le_lem_1838 L val_fld_2606.le g h h hg ⟨_, _, hν, val_fld_2606, by positivity, hπ, range⟩ 0
  linarith [convex_measure_le_lem_2070 g (x₀ ⊞₂ L.artin_galois_eventually_lem_124 0 h_poly_hyp_58) (L.artin_galois_eventually_lem_124 0 ξ), dist_comm (L.artin_galois_eventually_lem_124 0 ξ) (x₀ ⊞₂ L.artin_galois_eventually_lem_124 0 h_poly_hyp_58)]
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
