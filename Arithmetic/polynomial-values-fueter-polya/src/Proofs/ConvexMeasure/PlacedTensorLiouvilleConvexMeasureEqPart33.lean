module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleScalarConvexMeasureMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs176

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N}

theorem Closed2.convex_measure_eq_lem_826 (T : Closed2) (F G : T.X) (r : ℝ) :
    Chain2.coeffAbsSumDef F G r = (T.rel F.pt.1 (T.tensorPower (-r) G.pt.1)).toReal := by
  rw [Closed2.core_arithmetic_eq_lem_10086 F.pt.2 (Closed2.tendsto_mem_lem_8 _ G.pt.2), Chain2.coeffAbsSumDef, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, T.prop_fld_156, neg_neg]
  rfl

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f) {x x' : ConvexMeasureNs406 N} {I : Finset N}
include hf hp

theorem convex_measure_eq_lem_2328 (hx : Q x) (hx' : Q x') (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.tensorPower (-ϑ) (R.U x'))).toReal = integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  rw [R.core_arithmetic_eq_lem_324 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem convex_measure_eq_lem_124 (hx : Q x) (hx' : Q x') (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = ConvexMeasureNs406.integralDef_16 I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_20 1 r) := by
  have comm : ConvexMeasureNs406.integralDef_16 I x' x = ConvexMeasureNs406.integralDef_16 I x x' := by simp only [ConvexMeasureNs406.integralDef_16, sub_sq_comm]
  have hd : 0 ≤ ConvexMeasureNs406.integralDef_16 I x x' := Real.sqrt_nonneg _
  simp only [Chain2.integral_eq_lem_128, Closed2.convex_measure_eq_lem_826, e, e', R.convex_measure_eq_lem_2328 hf hp hx hx' h, R.convex_measure_eq_lem_2328 hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_eq_lem_220 hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem convex_measure_eq_lem_5496 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.tensorPower c (R.U x)) (R.T.tensorPower φ R.T.o)).toReal = integralDef_20 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.sqrt_disjoint_sum_le_lem, ← R.convex_measure_eq_lem_2328 hf hp hx hQ.zero hI.combinatorics_graph_eq_lem_4736,
    ← Closed2.convex_measure_eq_lem_4098 c (R.mem x hx) (R.T.submodule_lt_lem_10 _ _ ho), ← Closed2.core_arithmetic_eq_lem_15122 _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem convex_measure_eq_lem_5074 (hx : Q x) {ξ val_fld_48 : ℝ} (h₀ : 0 < val_fld_48) (le : val_fld_48 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.tensorLiouvilleDef_6 ξ)) (e' : n'.pt.1 = R.U (x.tensorLiouvilleDef_6 val_fld_48)) : n' = polynomial_rings_eq_lem_2166 Chain2.o n (val_fld_48 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have sumZmodDef_10 : (Chain2.o : R.T.X).pt.1 = R.U ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.tensorLiouvilleDef_6 η)),
      dist Chain2.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_20 1 r) := fun hη _ em => by
    rw [dist_comm, R.convex_measure_eq_lem_124 hf hp (hQ.scale hx hη) hQ.zero (hI.tensorLiouvilleDef_6 hη).combinatorics_graph_eq_lem_4736 em sumZmodDef_10,
      (hI.tensorLiouvilleDef_6 hη).sqrt_disjoint_sum_le_lem, (hQ.plus hx).combinatorics_graph_eq_lem_6066 hη]
  refine convex_measure_eq_lem_4812 ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.convex_measure_eq_lem_124 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.combinatorics_graph_prop_lem_1300 h₀ hξ) e' e, hI.abs_eq_lem_1332 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem convex_measure_le_lem_2754 (hx : Q x) {ξ val_fld_48 : ℝ} (h₀ : 0 < val_fld_48) (le : val_fld_48 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.tensorPower (ξ * β) (R.U (x.tensorLiouvilleDef_6 ξ)) ≤ R.T.tensorPower (val_fld_48 * β) (R.U (x.tensorLiouvilleDef_6 val_fld_48)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.convex_measure_eq_zero_lem_1046 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (Chain2.convex_measure_eq_lem_5340 Chain2.o n (τ := val_fld_48 / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.convex_measure_eq_lem_5074 hQ hf hp hx h₀ le e e'] at term
  have IsIdealCardAbsExistsPred := (ConvexMeasureNs1242.shift (-(val_fld_48 * β))).monotone term
  rw [OrderIso.map_inf, ← ConvexMeasureNs1242.shift_add, ← ConvexMeasureNs1242.shift_add,
    show -(val_fld_48 * β) + val_fld_48 / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(val_fld_48 * β) + -(1 - val_fld_48 / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ConvexMeasureNs1242.convex_measure_eq_lem_4136] at IsIdealCardAbsExistsPred
  rw [← e, ← e', R.T.prop_fld_156, R.T.prop_fld_156, ← CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.T.o]
  exact IsIdealCardAbsExistsPred

theorem convex_measure_eq_lem_6990 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.coeffAbsSumDef (R.T.o ⊓ R.T.tensorPower c (R.U x)) φ = integralDef_20 x.norm (c - φ) - integralDef_20 x.norm c := by
  have e := Closed2.core_arithmetic_eq_lem_18956 (R.T.submodule_lt_lem_10 c _ (R.mem x hx)) hφ
  have e₀ := R.convex_measure_eq_lem_5496 hQ hf hp hx c 0
  rw [Closed2.convex_measure_mem_lem_46 (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262, R.convex_measure_eq_lem_5496 hQ hf hp hx, e₀] at e
end ConvexMeasureNs1674

end PlacedTensorLiouville
