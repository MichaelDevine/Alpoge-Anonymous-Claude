module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1858
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)} {m : ℕ}

theorem convex_measure_prop_of_measurable_lem_32 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold IsPrimeZmodLtPred4; funext μ; simp [show ¬ i < j by omega]

theorem convex_measure_eq_lem_4426 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem convex_measure_eq_of_zmod_lem_210 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l)
    (hm : m < n) {w : towerBound → ZMod (p ^ n)} (hw : MatrixLinearNs1134 w) :
    primeZmodDef_20 S n (IsPrimeZmodLtPred4 (m + 1) ((lo η l).toNNReal • convexMeasureDef_566 η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (zmodZmodDef p (m + 1) ∘ w) := by
  obtain ⟨hmeas, supp_coeff_le_of_mvpoly_poly_lem_80, h_mem_hyp_1406⟩ := measurable_eq_zero_lem_2 h_le_hyp_860
  rw [convex_measure_eq_of_measurable_lem_34 S hmeas ⟨_, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hm hw, convex_measure_eq_zero_lem_654 h_mem_hyp_1406, S.matrix_linear_eq_lem_7334 (measurable_subset_lem h_le_hyp_860) _ hm hw]
  congr 1
  show S.Z (convexMeasureDef_566 η l) (m + 1) (zmodZmodDef p (m + 1) ∘ w) = _
  rw [S.link η l h h_le_hyp_860 L (m + 1) _ (ConvexMeasureNs1282.convex_measure_le_lem_882 hm hw)]

theorem convex_measure_eq_of_zmod_lem_528 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l)
    (hm : m < n) {w : towerBound → ZMod (p ^ n)} (hw : MatrixLinearNs1134 w) :
    primeZmodDef_20 S n (IsPrimeZmodLtPred4 m ((lo η l).toNNReal • convexMeasureDef_566 η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (zmodZmodDef p (m + 1) ∘ w) := by
  obtain ⟨hmeas, supp_coeff_le_of_mvpoly_poly_lem_80, h_mem_hyp_1406⟩ := measurable_eq_zero_lem_2 h_le_hyp_860
  rw [convex_measure_eq_of_measurable_lem_34 S hmeas ⟨_, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hm.le hw, convex_measure_eq_zero_lem_654 h_mem_hyp_1406, S.matrix_linear_eq_lem_7334 (measurable_subset_lem h_le_hyp_860) _ hm.le hw]
  congr 1
  show S.Z (convexMeasureDef_566 η l) m (zmodZmodDef p m ∘ w) = L.G m (zmodZmodDef p m ∘ (zmodZmodDef p (m + 1) ∘ w))
  rw [S.link η l h h_le_hyp_860 L m _ (ConvexMeasureNs1282.convex_measure_le_lem_882 hm.le hw)]
  congr 1
  funext ω
  exact (zmod_iff_lem_56 (Nat.le_succ m) hm _).symm

theorem convex_measure_eq_of_zmod_lem_70 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l)
    (hm : m < n) {w : towerBound → ZMod (p ^ n)} (hw : MatrixLinearNs1134 w) (ε ε' : ℝ≥0) :
    primeZmodDef_20 S n (ε • IsPrimeZmodLtPred4 m ((lo η l).toNNReal • convexMeasureDef_566 η l) + ε' • IsPrimeZmodLtPred4 (m + 1) ((lo η l).toNNReal • convexMeasureDef_566 η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (zmodZmodDef p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (zmodZmodDef p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, supp_coeff_le_of_mvpoly_poly_lem_80, -⟩ := measurable_eq_zero_lem_2 h_le_hyp_860
  have hb := convex_measure_prop_of_measurable_lem_32 (n := n) hm.le hmeas supp_coeff_le_of_mvpoly_poly_lem_80
  have hb' := convex_measure_prop_of_measurable_lem_32 (n := n) (j := m + 1) hm hmeas supp_coeff_le_of_mvpoly_poly_lem_80
  rw [convex_measure_eq_lem_6886 S (convex_measure_eq_lem_4426 hb ε) (convex_measure_eq_lem_4426 hb' ε') hw, artin_galois_mem_lem_746 S hb ε hw, artin_galois_mem_lem_746 S hb' ε' hw,
    convex_measure_eq_of_zmod_lem_528 S h h_le_hyp_860 L hm hw, convex_measure_eq_of_zmod_lem_210 S h h_le_hyp_860 L hm hw, convex_measure_eq_lem_5054, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem card_le_of_zmod_lem_34 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (zmodDef_6 p N (zmodZmodDef_60 S n m ((lo η l).toNNReal • convexMeasureDef_566 η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • convexMeasureDef_566 η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * absDef_16 η)) := by
  obtain ⟨L⟩ := tensor_liouville_exists_lem_56 (D := D) h
  obtain ⟨O, val_fld_5668, -, -⟩ := L.step m
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂)) := ConvexMeasureNs1282.zmod_le_lem_34 hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.sum_le_lem_8; have := h.val_fld_1200
    nlinarith
  have matrix_linear_eq_lem_5150 : 2 * Real.exp (absDef_16 η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.val_fld_3528
    have h4 := h.val_fld_1200
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold absDef_16
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := ConvexMeasureNs1798.Lift.convex_measure_prop_of_exp_card_lem_14 h (L.good m) h_exp_le_hyp_114 N val_fld_5668 (α := 1) le_rfl matrix_linear_eq_lem_5150 s
  have h_le_hyp_918 : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • zmodDef_6 p N (fun v => (lo η l).toNNReal •
        convexMeasureDef_462 (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) v) s)
        (convexMeasureDef_462 (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) s) ≤ η * √(2 * absDef_16 η) / N.card := key.2.2
  have val_fld_2938 : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [CoreArithmeticNs3666.zero_smul']
  rw [val_fld_2938] at h_le_hyp_918
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le prop_fld_734] at h_le_hyp_918
  have val_fld_5684 : zmodZmodDef_60 S n m ((lo η l).toNNReal • convexMeasureDef_566 η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      convexMeasureDef_462 (L.G (m + 1)) ((L.G m).up (m + 1)) (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) v := by
    funext v
    exact convex_measure_eq_of_zmod_lem_10 S h h_le_hyp_860 L hm hE v
  have hU := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
  have h_mem_hyp_44 : zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • convexMeasureDef_566 η l) E₁ E₂ s =
      (lo η l).toNNReal • convexMeasureDef_462 (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) s := by
    unfold zmodDef_264 zmodDef_164 convexMeasureDef_462
    rw [convex_measure_eq_of_zmod_lem_70 S h h_le_hyp_860 L hm (MatrixLinearNs1134.computable_eq_lem_10 hU), convex_measure_eq_of_zmod_lem_70 S h h_le_hyp_860 L hm (MatrixLinearNs1134.snd hU), ← convex_measure_eq_lem_5054,
      convex_measure_eq_of_zmod_lem_410 hm, convex_measure_eq_of_zmod_lem_36]
  rw [val_fld_5684, h_mem_hyp_44, smul_smul]
  set X := zmodDef_6 p N (fun v => (lo η l).toNNReal •
    convexMeasureDef_462 (L.G (m + 1)) ((L.G m).up (m + 1)) (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  have h_step_hyp_41694 : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have h_lt_hyp_660 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * absDef_16 η) / N.card) :=
        mul_le_mul_of_nonneg_left h_le_hyp_918 c.coe_nonneg
    _ = lo η l * (η * √(2 * absDef_16 η)) := by
        rw [h_step_hyp_41694, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h_lt_hyp_660.ne'
        linear_combination (lo η l * (η * √(2 * absDef_16 η))) * hinv

end AnalyticZeroFree.Cone
