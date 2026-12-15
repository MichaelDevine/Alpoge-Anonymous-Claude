module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6
import Proofs.ConvexMeasure.ConvexMeasureNs340ConvexMeasureEqPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def expIntegralDef (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def IsNormAbsLePred (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace CoreArithmeticNs2054
variable {r : PolynomialRingsNs2058 E E} (h : CoreArithmeticNs2054 r) (ρ : CoreArithmeticNs1212 r)
include h

theorem norm_eq_lem_84 (e : E) (b : ℝ) :
    ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (IsNormAbsLePred ‖e‖ b) := by
  obtain ⟨W⟩ := ConvexMeasureNs340.convex_measure_ne_lem_82 h ρ
  rw [← ConvexMeasureNs340.convex_measure_eq_lem_1974 h ρ, ← ConvexMeasureNs340.convex_measure_eq_lem_3256 h W,
    ConvexMeasureNs340.norm_eq_zero_lem_10 h W, IsNormAbsLePred, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem convex_measure_eq_of_norm_lem_12 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem ξ a ⟨0, 0⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (IsAbsLePred114 p q s a b) := by
  obtain ⟨W⟩ := ConvexMeasureNs340.convex_measure_ne_lem_82 h ρ
  have hξ := ConvexMeasureNs340.convex_measure_le_lem_212 ρ ξ a ⟨0, 0⟩
  have hη := ConvexMeasureNs340.convex_measure_le_lem_212 ρ η b ⟨0, 0⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ConvexMeasureNs340.core_arithmetic_ne_lem_28 h ρ ξ a 0,
    ConvexMeasureNs340.core_arithmetic_ne_lem_28 h ρ η b 0⟩) (ConvexMeasureNs340.core_arithmetic_eq_lem_17832 hξ hη ▸ le_add_self)
  rw [← ENNReal.ofReal_toReal hfin, ← ConvexMeasureNs340.convex_measure_eq_lem_254 W (le_inf hξ hη)
    (inf_le_left.trans (ConvexMeasureNs340.convex_measure_le_lem_1070 ρ ξ a 0)),
    ← ConvexMeasureNs340.convex_measure_eq_lem_5018 h W, ← FilteredRingGrading.tendsto_eq_lem_66,
    ConvexMeasureNs340.convex_measure_eq_of_norm_lem_4 h W ξ η hp hq hs,
    convexMeasureDef_62, IsAbsLePred114, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem tensor_liouville_eq_lem_650 (ξ : E) (β β' : ℝ) :
    r.IsCardExistsPred (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) =
      expIntegralDef ‖ξ‖ β β' := by
  obtain ⟨ρ'⟩ := CoreArithmeticNs760.core_arithmetic_eq_lem_7472 r
  obtain ⟨W⟩ := ConvexMeasureNs340.convex_measure_ne_lem_82 h ρ'
  have key := ρ'.tensor_liouville_eq_lem_50 (fun o : Bool => if o then (⟨ξ, β⟩ : Tag E) else ⟨0, β'⟩)
    (fun _ : Unit => (⟨0, 0⟩ : Tag E))
  simp only [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low, Fintype.univ_bool, univ_unique, sup_insert, sup_singleton,
    inf_singleton, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false,
    ConvexMeasureNs340.exp_integral_eq_lem_8 h W, ConvexMeasureNs340.norm_eq_zero_lem_10 h W] at key
  rw [lintegral_map (by fun_prop) (by fun_prop)] at key
  rw [expIntegralDef, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), key, ENNReal.toReal_ofReal (by unfold CoreArithmeticNs760.IsCardExistsPred; positivity)]

theorem tensor_liouville_eq_lem_870 (ζ : E) (β β' : ℝ) :
    r.IsCardExistsPred (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) =
      expIntegralDef ‖ζ‖ β β' := by
  rw [← h.matrix_lt_lem.tensor_liouville_eq_lem_650 ζ β β', CoreArithmeticNs760.IsCardExistsPred, CoreArithmeticNs760.IsCardExistsPred]
  erw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  congr 2 <;> funext o <;> first | rfl | (cases o <;> simp [Tag.mvpoly_poly_eq_lem_14])

end CoreArithmeticNs2054
end PlacedTensorLiouville.LiouvilleMeasureExtraction
