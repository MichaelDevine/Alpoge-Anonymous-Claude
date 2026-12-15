module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem zmod_eq_lem_952 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (h1 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : towerBound → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    (hi : Indep E Z) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z =
      Cone.ideal_mem_of_mvpoly_poly_lem S n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z := by
  classical
  obtain ⟨h_exp_le_hyp_114, hi'⟩ := hi.wittSubspaceDef_454 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := convex_measure_eq_lem_4232 (Cone.convex_measure_eq_lem_2708 S ha).eqv (Cone.convex_measure_eq_lem_5502 S ha h1) h_exp_le_hyp_114 hi' fun d α => κ α d
  have h_step_hyp_46074 : ∀ α, MatrixLinearNs1134 fun ω => E ω α := fun α =>
    hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_ncard_lt_hyp : Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n a E :=
    convex_measure_eq_lem_5068 fun α _ => Cone.convex_measure_eq_of_zmod_lem_574 S (ha α) (u α) (h_step_hyp_46074 α)
  rw [h_ncard_lt_hyp, one_smul] at key
  exact key

end AnalyticZeroFree.Field
