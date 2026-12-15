module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1802ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs400MatrixLinearLe
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs362

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52 CombinatoricsGraphNs104

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_of_inj_lem_6 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) {A : towerBound → Γ} {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R')
    (hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, ConvexMeasureConeNs2 A (y v)) (hX : ∀ v, ConvexMeasureConeNs2 X (y' v)) :
    dist ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y R hy).matrixLinearDef_38.convex_measure_eq_lem_120
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := matrix_linear_exists_lem_288.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_log_hyp_334.1
  have h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    exact congrArg Prod.fst (matrix_eq_zero_lem_168 h)
  have h_le_hyp_6646 : DependsOn X (J : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    exact congrArg Prod.snd (matrix_eq_zero_lem_168 h)
  obtain ⟨g₀, I', h_step_hyp_48038, hex⟩ := disjoint_exists_lem_6 J J
  have h_step_hyp_30916 : DependsOn (convex_measure_eq_lem_1760 g₀ X) (I' : Set CombinatoricsGraphNs16) := by
    have h := hex.combinatorics_graph_prop_of_disjoint_lem (J := ∅) (by simp) (Z := X) (by simpa using h_le_hyp_6646)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_step_hyp_48038).1.symm
  have h_mem_hyp_3324 : MatrixLinearNs1134 A := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_log_hyp_334
  have hUY : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g₀ X) := (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_hyp_334).convex_measure_eq_lem_1760 g₀
  have h_le_hyp_12510 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A (convex_measure_eq_lem_1760 g₀ X)) := convex_measure_iff_lem_102.2 ⟨h_mem_hyp_3324, hUY, convex_measure_prop_of_disjoint_lem_2 h_dvd_hyp_154 h_step_hyp_30916 hdisj⟩
  obtain ⟨g, hgA, h_le_hyp_11190⟩ := combinatorics_graph_eq_lem_380 h_log_hyp_334.1 h_le_hyp_12510.1 (core_arithmetic_eq_lem_17486 h_log_hyp_334 h_le_hyp_12510)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g₀ X) (g • y' v) := fun v => by
    rw [← h_le_hyp_11190]
    exact (hX v).smul g
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y v) R := fun v => Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hy v) g
  have hint' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y' v) R' := fun v => Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hy' v) g
  have hints : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • (y v ⊞₂ y' v)) (R + R') := fun v => Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hs v) g
  have prod_prop_lem : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← prod_prop_lem v]
    exact hints v
  have key := ConvexMeasureNs400.convex_measure_prop_of_inj_lem_28 hν matrix_linear_exists_lem_288 h_le_hyp_12510 (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_dvd_hyp_154 h_step_hyp_30916 hdisj
  have convexMeasureDef_462 : ∀ (u₁ tensorLiouvilleDef_56 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u₁ v) S)
      (h₂ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (tensorLiouvilleDef_56 v) S), u₁ = tensorLiouvilleDef_56 →
      (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) u₁ S h₁).matrixLinearDef_38.convex_measure_eq_lem_120
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) tensorLiouvilleDef_56 S h₂).matrixLinearDef_38.convex_measure_eq_lem_120
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ tensorLiouvilleDef_56 S h₁ h₂ e
    subst e
    rfl
  have CoreArithmeticNs3744 := ConvexMeasureNs1802.convex_measure_eq_of_matrix_det_lem (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := ConvexMeasureNs1802.convex_measure_eq_of_matrix_det_lem (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) g y' R' hy' hint' hp
  have PolynomialRingsNs606 := ConvexMeasureNs1802.convex_measure_eq_of_matrix_det_lem (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) g y R hy hint hp
  have L1 := convexMeasureDef_462 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (prod_prop_lem v).symm)
  have ArtinGaloisNs1838 := convexMeasureDef_462 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans CoreArithmeticNs3744, E2, ArtinGaloisNs1838.symm.trans PolynomialRingsNs606] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ArtinDedekindLSeries.ConvexMeasureNs362
