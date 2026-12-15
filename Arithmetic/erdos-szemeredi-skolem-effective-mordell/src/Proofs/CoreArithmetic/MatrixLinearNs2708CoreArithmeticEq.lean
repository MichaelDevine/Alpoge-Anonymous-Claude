module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (a b c : M.F)

theorem core_arithmetic_eq_lem_8316 : primeDef_210 a b c (0 : AlgClosureLoc6 p) = a := ite_eq_left rfl
theorem core_arithmetic_eq_lem_11588 : primeDef_210 a b c (1 : AlgClosureLoc6 p) = b := by simp [primeDef_210]
theorem core_arithmetic_eq_lem_1450 : primeDef_210 a b c ∞ = c := by simp [primeDef_210]
theorem core_arithmetic_iff_lem_1050 {P : OnePoint (AlgClosureLoc6 p) → Prop} : (∀ v ∈ primeDef_168 p, P v) ↔ P (0 : AlgClosureLoc6 p) ∧ P (1 : AlgClosureLoc6 p) ∧ P ∞ := by
  simp only [primeDef_168, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev coreArithmeticDef_844 (s : OnePoint (AlgClosureLoc6 p)) : M.F := convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) s

theorem core_arithmetic_eq_lem_11374 (s : AlgClosureLoc6 p) : coreArithmeticDef_844 b a c (1 - s : AlgClosureLoc6 p) = coreArithmeticDef_844 a b c s := by
  classical
  let γ : GL (Fin 2) (AlgClosureLoc6 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : AlgClosureLoc6 p, γ • (t : OnePoint (AlgClosureLoc6 p)) = (1 - t : AlgClosureLoc6 p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = (1 : AlgClosureLoc6 p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = (0 : AlgClosureLoc6 p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (AlgClosureLoc6 p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (primeDef_168 p).image (γ • ·) = primeDef_168 p := by
    simp only [primeDef_168, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [coreArithmeticDef_844, coreArithmeticDef_844, ← convex_measure_eq_lem_5206 p _ (primeDef_210 a b c) s γ, nodes, fin]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ (core_arithmetic_iff_lem_1050.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_11588]
  · rw [inv_smul_eq_iff.2 e₀.symm, core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_11588]
  · rw [inv_smul_eq_iff.2 e.symm, core_arithmetic_eq_lem_1450, core_arithmetic_eq_lem_1450]

section ArtinGaloisNs2458
variable {a b c} {N : ConvexMeasureCellNs8 M} (ha : N.WittSubspacePointsNs4 a) (hb : N.WittSubspacePointsNs4 b) (hc : N.WittSubspacePointsNs4 c) (s : OnePoint (AlgClosureLoc6 p))
include ha hb hc
private theorem core_arithmetic_mem_lem_130 : ∀ v ∈ primeDef_168 p, N.WittSubspacePointsNs4 (primeDef_210 a b c v) :=
  core_arithmetic_iff_lem_1050.2 ⟨by rwa [core_arithmetic_eq_lem_8316], by rwa [core_arithmetic_eq_lem_11588], by rwa [core_arithmetic_eq_lem_1450]⟩
theorem core_arithmetic_eq_lem_20446 : N.WittSubspacePointsNs4 (coreArithmeticDef_844 a b c s) := convex_measure_prop_lem_498 p _ _ s N.matrix_linear_eq_lem_3368 (core_arithmetic_mem_lem_130 ha hb hc)
theorem core_arithmetic_eq_lem_1908 : coreArithmeticDef_844 a b (c ⊞₂ N.up) s = coreArithmeticDef_844 a b c s ⊞₂ N.up := by
  classical
  have keep := sum_mem_lem_820 p _ _ s N.matrix_linear_eq_lem_3368 (core_arithmetic_mem_lem_130 ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [primeDef_168]), one_smul] at keep
  refine (convex_measure_eq_zero_lem_892 p _ _ _ _ (core_arithmetic_iff_lem_1050.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_8316, ite_eq_right (OnePoint.coe_ne_infty _), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
  · rw [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_11588, ite_eq_right (OnePoint.coe_ne_infty _), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
  · rw [core_arithmetic_eq_lem_1450, core_arithmetic_eq_lem_1450, ite_eq_left rfl, one_smul]
end ArtinGaloisNs2458

theorem core_arithmetic_eq_lem_3460 {m : ℕ} {κ : ℝ} (X : MatrixLinearNs850 m M κ) (g : MatrixLinearNs806 p m) (s : OnePoint (AlgClosureLoc6 p)) :
    X.a g • coreArithmeticDef_844 a b c s = coreArithmeticDef_844 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (convex_measure_prop_lem_1358 p _ _ s (X.act.hom g) (X.act.matrixLinearDef_900 g Unit)).symm.trans
    (convex_measure_eq_zero_lem_892 p _ _ _ _ (core_arithmetic_iff_lem_1050.2 ⟨?_, ?_, ?_⟩))
  · rw [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_8316]; rfl
  · rw [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_11588]; rfl
  · rw [core_arithmetic_eq_lem_1450, core_arithmetic_eq_lem_1450]; rfl

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2708
