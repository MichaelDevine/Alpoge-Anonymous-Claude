module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocal2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart16
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Full

private theorem convex_measure_eq_lem_2310 (Z : Full) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (β β' : ℝ) :
    Z.J (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = ((Z.F x).convex_measure_eq_lem_126 β ⊔ (Z.F x').convex_measure_eq_lem_126 β').integrable_integral_eq_of_tendsto_lem := by
  have units : IsMatrixMatrixExistsPred18 (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β').v := (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β').2
  rw [← Z.rep.deg _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'), convex_measure_eq_lem_5310, convex_measure_eq_lem_732 Z.rep.mass units]
  refine congrArg _ (FilteredRingGrading.ext (funext fun b => ?_))
  rw [convex_measure_eq_lem_560, convex_measure_eq_of_matrix_lem_132, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  exact congrArg₂ _ (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _) (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _)

namespace Local2
variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ

private theorem convex_measure_eq_lem_2022 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : D.primePrimeDef_18.ConvexMeasureNs2106 (Z.F x) (D.R.U x) := by
  simpa only [ConvexMeasureNs1244.ConvexMeasureNs2106, D.prop_fld_1960 x _ hx] using
    D.R.convex_measure_eq_lem_6252 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) hx

private theorem convex_measure_eq_lem_5898 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (β β' : ℝ) :
    D.R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (D.R.T.tensorPower (-β) (D.R.U x) ⊔ D.R.T.tensorPower (-β') (D.R.U x')) =
      ((Z.F x).convex_measure_eq_lem_126 β ⊔ (Z.F x').convex_measure_eq_lem_126 β').integrable_integral_eq_of_tendsto_lem := by
  rw [← Z.convex_measure_eq_lem_2310 hx hx', Z.model.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hx hx', ← Z.convex_measure_eq_of_prime_lem_54 hℓ D.R hx hx',
    ← (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hx hx', ← D.R.value _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'), CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  exact congrArg _ (congrArg₂ _ (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _).symm (CoreArithmeticNs170.Sub.matrix_eq_lem_2682 _).symm)

private theorem convex_measure_le_lem_1624 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (b b' t : ℝ) :
    D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.expDef_6 x b t ⊔ D.R.expDef_6 x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.CombinatoricsGraphNs34 → (y.tensorLiouvilleDef_6 (Real.exp t)).CombinatoricsGraphNs34 := fun hy => convex_measure_eq_lem_7592.scale hy pos
  have step : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.CombinatoricsGraphNs34 → ∀ a,
      ((Z.F (y.tensorLiouvilleDef_6 (Real.exp t))).convex_measure_eq_lem_126 (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.tensorLiouvilleDef_6 (Real.exp t)) = _ := Z.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 Z.model hy ne
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, scale, FilteredRingGrading.convex_measure_eq_lem_7182 ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.convex_measure_eq_lem_2022 hℓ (plus hx)).convex_measure_eq_lem_126 (-(Real.exp t * b))).convex_measure_le_lem_1414 Z.rep.mass
    ((D.convex_measure_eq_lem_2022 hℓ (plus hx')).convex_measure_eq_lem_126 (-(Real.exp t * b'))) (D.convex_measure_eq_lem_5898 hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem convex_measure_eq_lem_3776 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (b φ : ℝ) :
    D.R.T.toCoreArithmeticNs3730.MatrixLinearExpansionNs atTop (D.R.expDef_6 x b) fun _ => D.R.T.coreArithmeticDef_804 φ (D.R.convex_measure_eq_lem_4730 x b) := by
  refine (Closed2.tendsto_eq_lem_182 (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.submodule_lt_lem_10 _ _ (D.R.mem _ ?_)))
    (D.R.exp_eq_lem_8 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ convex_measure_eq_lem_7592.zero
  · exact convex_measure_eq_lem_7592.scale hx (Real.exp_pos t)

theorem convex_measure_eq_lem_7610 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (b b' : ℝ) :
    D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b) ⊔ D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.primePrimeDef_18.IsPolynomialRingsExistsPred102 S ∈ D.R.T.C Unit := fun S => (D.primePrimeDef_18.pure S).1.1
  refine le_antisymm (Closed2.convex_measure_le_lem_3230 (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.mono.le_map_sup _ _)
  rw [D.prop_fld_1960 x b hx, D.prop_fld_1960 x' b' hx', Closed2.coreArithmeticDef_804, sup_sup_distrib_right]
  exact D.R.T.toCoreArithmeticNs3872.core_arithmetic_le_lem_884 (((D.convex_measure_eq_lem_3776 hℓ hx b φ).abs_eq_lem_14 (D.convex_measure_eq_lem_3776 hℓ hx' b' φ)).mono
    (.of_forall (D.convex_measure_le_lem_1624 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem convex_measure_eq_of_matrix_lem_36 {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ) (h : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => D.R.convex_measure_eq_lem_4730 (c.pow (x i)) (a i)) =
      D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => D.R.convex_measure_eq_lem_4730 (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i))) (a i)) := by
  have key := D.R.convex_measure_prop_of_matrix_lem convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R)
    (inf_place_fld_8 := {y : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16 // ∀ j, (y j).ConvexMeasureNs1992 (c.I j)}) (fun y => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.convex_measure_eq_lem_7032 y.2).2) (fun y => (c.convex_measure_eq_lem_7032 y.2).1)
    ⟨⟨fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, fun _ => ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, c.convex_measure_eq_lem_78.2, c.convex_measure_eq_lem_78.1⟩ 1 one_pos
    (fun v y ξ β hξ core_arithmetic_eq_lem_15176 => by
      simpa only [one_mul, (c.convex_measure_eq_lem_2150 (hξ _) _).1, (c.convex_measure_eq_lem_2150 (hξ _) _).2] using
        Z.prime_fld_2 ℓ hℓ c v (fun i j => ((y i).1 j).tensorLiouvilleDef_6 (ξ i)) β core_arithmetic_eq_lem_15176 fun i j => ((y i).2 j).tensorLiouvilleDef_6 (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end Local2
end Full

end PlacedTensorLiouville
