module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleScalarConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableAbsIntegralPart4
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart29

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs176

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {Q : ConvexMeasureNs406 N → Prop} {f : MatrixStruct66 N}

theorem Closed2.convex_measure_eq_lem_826 (T : Closed2) (F G : T.X) (r : ℝ) :
    Chain2.coeffAbsSumDef F G r = (T.rel F.pt.1 (T.tensorPower (-r) G.pt.1)).toReal := by
  rw [T.prop_fld_156, neg_neg, ConvexMeasureNs1682.convex_measure_eq_lem_6992]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_left))).symm

namespace ConvexMeasureNs1674
variable (R : ConvexMeasureNs1674 Q f) (hQ : CoreArithmeticModelNs6 Q) (hf : CoreArithmeticNs134 Q f) (hp : IsConvexMeasureEqPred138 Q f) {x x' : ConvexMeasureNs406 N} {I
    : Finset N}
include hf hp

theorem convex_measure_eq_lem_2328 (hx : Q x) (hx' : Q x') (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.tensorPower (-ϑ) (R.U x'))).toReal = integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  rw [R.core_arithmetic_eq_lem_324 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem convex_measure_eq_lem_124 (hx : Q x) (hx' : Q x') (h : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = ConvexMeasureNs406.integralDef_16 I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_20 1 r) := by
  have d0 : 0 ≤ ConvexMeasureNs406.integralDef_16 I x x' := Real.sqrt_nonneg _
  have hd : ConvexMeasureNs406.integralDef_16 I x' x = ConvexMeasureNs406.integralDef_16 I x x' := by
    unfold ConvexMeasureNs406.integralDef_16; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have coeffAbsSumDef : ∀ r, n.coeffAbsSumDef n' r + n'.coeffAbsSumDef n r = 2 * integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') r := fun r => by
    rw [R.T.convex_measure_eq_lem_826, R.T.convex_measure_eq_lem_826, e, e', R.convex_measure_eq_lem_2328 hf hp hx hx' h, R.convex_measure_eq_lem_2328 hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.coeffAbsSumDef n' r + n'.coeffAbsSumDef n r)) = _
  simp_rw [coeffAbsSumDef]
  rw [MeasureTheory.integral_const_mul, integral_eq_lem_220 d0]
  congr 1
  ring

include hQ
theorem convex_measure_eq_lem_5496 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.tensorPower c (R.U x)) (R.T.tensorPower φ R.T.o)).toReal = integralDef_20 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.tensorPower φ R.T.o = R.T.tensorPower c (R.T.tensorPower (-(c - φ)) (R.U ConvexMeasureNs406.mvpoly_poly_eq_lem_20)) := by
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ o, R.U_zero]; congr 1; ring
  rw [e, Closed2.convex_measure_eq_lem_4098 _ (R.mem x hx) (R.T.submodule_lt_lem_10 _ _ o), R.convex_measure_eq_lem_2328 hf hp hx hQ.zero
      hI.combinatorics_graph_eq_lem_4736,
    hI.sqrt_disjoint_sum_le_lem]

private theorem convex_measure_eq_lem_5074 (hx : Q x) {ξ val_fld_48 : ℝ} (h₀ : 0 < val_fld_48) (le : val_fld_48 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.tensorLiouvilleDef_6 ξ)) (e' : n'.pt.1 = R.U (x.tensorLiouvilleDef_6 val_fld_48)) : n' = polynomial_rings_eq_lem_2166 Chain2.o n (val_fld_48 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (Chain2.o : R.T.X).pt.1 = R.U ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.tensorLiouvilleDef_6 y) →
      dist Chain2.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), integralDef_20 1
          r) := fun hy em => by
    rw [dist_comm, R.convex_measure_eq_lem_124 hf hp (hQ.scale hx hy) hQ.zero (hI.tensorLiouvilleDef_6 hy).combinatorics_graph_eq_lem_4736 em o,
      (hI.tensorLiouvilleDef_6 hy).sqrt_disjoint_sum_le_lem, (hQ.plus hx).combinatorics_graph_eq_lem_6066 hy]
  refine CoreArithmeticNs176.convex_measure_eq_lem_4812 ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.convex_measure_eq_lem_124 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.combinatorics_graph_prop_lem_1300 h₀ hξ) e' e,
      hI.abs_eq_lem_1332 h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem convex_measure_le_lem_2754 (hx : Q x) {ξ val_fld_48 : ℝ} (h₀ : 0 < val_fld_48) (le : val_fld_48 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.tensorPower (ξ * β) (R.U (x.tensorLiouvilleDef_6 ξ)) ≤ R.T.tensorPower (val_fld_48 * β) (R.U (x.tensorLiouvilleDef_6 val_fld_48)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.convex_measure_eq_zero_lem_1046 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (Chain2.convex_measure_eq_lem_5340 Chain2.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.convex_measure_eq_lem_5074 hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((ConvexMeasureNs1242.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.tensorPower (-a) A :=
    fun a A => by rw [R.T.prop_fld_156, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (Chain2.o : R.T.X).pt.1 = R.T.o from CoreArithmeticNs170.Sub.matrix_mem_lem_262 _,
    show val_fld_48 / ξ * (ξ * β) = val_fld_48 * β by field_simp,
    show -(-(1 - val_fld_48 / ξ) * (ξ * β)) = (ξ - val_fld_48) * β by field_simp] at key
  have o' := R.T.submodule_lt_lem_10 (-(val_fld_48 * β)) _ o
  have h_eq_hyp_3126 := R.T.submodule_lt_lem_10 ((ξ - val_fld_48) * β) _ mU
  have := (Closed2.submodule_abs_le_lem_32 (val_fld_48 * β) ((R.T.C Unit).inf_mem o' h_eq_hyp_3126) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [Closed2.convex_measure_eq_lem_2640 _ o' h_eq_hyp_3126, ← Closed2.core_arithmetic_eq_lem_15122 _ _ o, ← Closed2.core_arithmetic_eq_lem_15122 _ _ mU, add_neg_cancel,
      Closed2.convex_measure_mem_lem_46 o,
    show val_fld_48 * β + (ξ - val_fld_48) * β = ξ * β by ring] at this

theorem convex_measure_eq_lem_6990 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.coeffAbsSumDef (R.T.o ⊓ R.T.tensorPower c (R.U x)) φ = integralDef_20 x.norm (c - φ) - integralDef_20 x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.convex_measure_eq_lem_5496 hQ hf hp hx c 0
  rw [Closed2.convex_measure_mem_lem_46 o, sub_zero] at h0
  rw [← CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.T.o, Closed2.core_arithmetic_eq_lem_18956 (R.T.submodule_lt_lem_10 _ _ (R.mem x hx)) hφ, CoreArithmeticNs170.Sub.matrix_mem_lem_262,
    R.convex_measure_eq_lem_5496 hQ hf hp hx, h0]
end ConvexMeasureNs1674

end PlacedTensorLiouville
