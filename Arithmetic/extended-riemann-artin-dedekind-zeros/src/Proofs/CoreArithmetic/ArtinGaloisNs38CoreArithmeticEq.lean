module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem core_arithmetic_eq_of_zmod_lem_198 (S : WittSubspaceNs1120 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) (ϱ : ℝ≥0) {G : towerBound → σ → ZMod (p ^ n)}
    {T : towerBound → Θ} (hG : MatrixLinearNs1134 G) (h_step_hyp_14776 : Indep G T) {y : W.M.F} (hy : ConvexMeasureConeNs2 T y) :
    (y ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A G) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T = y ⊞₂ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A G ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T) := by
  set c : towerBound → Unit := fun _ => () with hc
  have h_step_hyp_29650 : Loc T := h_step_hyp_14776.2.1
  have h_step_hyp_52530 : Loc (mvpoly_poly_eq_lem_28 G T) := Loc.mvpoly_poly_eq_lem_28 h_step_hyp_14776.1 h_step_hyp_29650
  have h_le_hyp_2232 : Indep c (mvpoly_poly_eq_lem_28 G T) := (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_step_hyp_52530).symm
  have h_card_hyp_30 : Indep c T := (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_step_hyp_29650).symm
  have h_step_hyp_61402 : Indep G (mvpoly_poly_eq_lem_28 c T) := (Indep.convex_measure_eq_lem_18 h_le_hyp_2232 h_step_hyp_14776).2
  have hm := (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hA).coreArithmeticDef_824 G hG
  have hmf : ConvexMeasureConeNs2 G (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A G) := AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S hA hG
  have h0 : ConvexMeasureConeNs14 (0 : W.M.F) := MatrixLinearNs2036.combinatorics_graph_eq_lem_170
  have h_step_hyp_32024 : ConvexMeasureConeNs2 c (0 : W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  have hF : ConvexMeasureConeNs2 T (ϱ • IsMvpolyPolyIdealEqZeroPred12 W T) := ConvexMeasureNs506.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_29650) ϱ
  have e1 := ConvexMeasureNs1308.convex_measure_eq_lem_2168 h_step_hyp_61402 h_card_hyp_30 hm hmf h0 h_step_hyp_32024 hy hF
  have e2 := ConvexMeasureNs1308.convex_measure_eq_lem_2168 h_le_hyp_2232 h_step_hyp_14776 h0 h_step_hyp_32024 hm hmf hy hF
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at e1 e2
  rw [convex_measure_eq_lem_5090 y, ← e1, e2]

theorem zmod_eq_lem_682 (S : WittSubspaceNs1120 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, A α 0 μ ≤ ϱ)
    {F : towerBound → σ → ZMod (p ^ n)} {T : towerBound → Θ} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F T)) {y : W.M.F} (hy : ConvexMeasureConeNs2 T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T =
      (y ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T := by
  classical
  obtain ⟨h_mem_hyp_2596, -, h_le_hyp_9538⟩ := convex_measure_iff_lem_102.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨h_step_hyp_37688, h_step_hyp_49238⟩ := h_le_hyp_9538.wittSubspaceDef_454 h_mem_hyp_2596 e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at h_step_hyp_37688 h_step_hyp_49238
  have hshift : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W T := by
    obtain ⟨h_exp_le_hyp_114, hi'⟩ := h_le_hyp_9538.wittSubspaceDef_454 h_mem_hyp_2596 fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := convex_measure_eq_lem_4232 (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hA).eqv (AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S hA h_lt_hyp_82) h_exp_le_hyp_114 hi'
      fun d α => φ α d
    have h_step_hyp_46074 : ∀ α, MatrixLinearNs1134 fun ω => F ω α := fun α =>
      h_mem_hyp_2596.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have h_ncard_lt_hyp : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F :=
      convex_measure_eq_lem_5068 fun α _ => AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 S (hA α) (u α) (h_step_hyp_46074 α)
    rw [h_ncard_lt_hyp] at key
    exact key
  rw [core_arithmetic_eq_of_zmod_lem_198 S hA ϱ h_step_hyp_37688 h_step_hyp_49238 hy, core_arithmetic_eq_of_zmod_lem_198 S hA ϱ h_mem_hyp_2596 h_le_hyp_9538 hy, hshift]

end ArtinDedekindLSeries.ArtinGaloisNs38
