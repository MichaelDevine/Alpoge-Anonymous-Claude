import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.MatrixLinearNs1044MatrixLinearExists

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1044
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V) {f g : E n → V} {y : E n}
theorem matrix_linear_eq_of_diff_lem_8 (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.IsConvexMeasureEqPred148 (f + g) y = G.IsConvexMeasureEqPred148 f y + G.IsConvexMeasureEqPred148 g y := by
  have a : ∀ j, core_arithmetic_eq_zero_lem_70 j (f + g) y = core_arithmetic_eq_zero_lem_70 j f y + core_arithmetic_eq_zero_lem_70 j g y ∧ polynomialRingsDef_2 j (f + g) y = polynomialRingsDef_2 j f y + polynomialRingsDef_2 j g y := fun j => by
    simp only [core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem matrix_linear_eq_of_diff_lem (c : ℂ) (h : DifferentiableAt ℝ f y) : G.IsConvexMeasureEqPred148 (c • f) y = c • G.IsConvexMeasureEqPred148 f y := by
  have a : ∀ j, core_arithmetic_eq_zero_lem_70 j (c • f) y = c • core_arithmetic_eq_zero_lem_70 j f y ∧ polynomialRingsDef_2 j (c • f) y = c • polynomialRingsDef_2 j f y := fun j => by
    simp only [core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end MatrixLinearNs1044

theorem matrix_linear_eq_lem_8268 : PolynomialRingsNs32 → IsConvexMeasureExistsPred12 → IsConvexMeasureExistsPred10 := by
  intro K convex_measure_eq_lem_7024 n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := convex_measure_eq_lem_7024 n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, matrix_linear_le_lem_238, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, matrix_linear_lt_lem_352, -⟩ := K.MatrixLinearNs238 n V G Z
  have sc : ∀ x : Z.M, IsDetLtPred (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 x)).1
  have matrix_linear_le_lem_2338 : ∀ u : Z.M → V, IsConvexMeasureEventuallyPred26 (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((matrix_linear_le_lem_238 u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have matrixLinearDef_666 : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | IsConvexMeasureEventuallyPred26 (G.rep u)}
      add_mem' := fun {u v} p q => (matrix_linear_le_lem_2338 _).2 fun x => by rw [mvpoly_poly_tot_deg_exists_lem_18]; exact ((matrix_linear_le_lem_2338 u).1 p x).add ((matrix_linear_le_lem_2338 v).1 q x)
      zero_mem' := (matrix_linear_le_lem_2338 _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (matrix_linear_le_lem_2338 _).2 fun x => by rw [matrixLinearDef_666]; exact ((matrix_linear_le_lem_2338 u).1 p x).const_smul a }
  have polynomial_rings_prop_lem_664 : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((matrix_linear_le_lem_2338 _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.convexMeasureDef_96 u.1, (matrix_linear_le_lem_238 _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.IsConvexMeasureEqPred148 · _) (mvpoly_poly_tot_deg_exists_lem_18 u.1 v.1 _)).trans (MatrixLinearNs1044.matrix_linear_eq_of_diff_lem_8 G (polynomial_rings_prop_lem_664 u x) (polynomial_rings_prop_lem_664 v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.IsConvexMeasureEqPred148 · _) (matrixLinearDef_666 a u.1 _)).trans (MatrixLinearNs1044.matrix_linear_eq_of_diff_lem G a (polynomial_rings_prop_lem_664 u x))) }
  have sg : ∀ u : Z.M → V, IsConvexMeasureEventuallyPred26 (G.rep u) → IsConvexMeasureEventuallyPred26 (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (matrix_linear_le_lem_2338 _).2 fun x =>
    (MatrixLinearNs1044.matrix_linear_exists_lem_20 (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (matrix_linear_lt_lem_352 (fun x => G.σ (Z.g x)) (by simp))) ((matrix_linear_le_lem_2338 u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := MatrixLinearNs1044.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.prop_fld_504, (K.CoreArithmeticNs2394 n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, abelianHeightsDef_526, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.CoreArithmeticNs2394 n V G _ (Z.pos x)).2.2.1 u u0) abelianHeightsDef_526) fun s p s' p' => ((K.CoreArithmeticNs3264 n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, convex_measure_eq_lem_7024 := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end ProjectiveVarieties.CoreArithmeticNs3214
