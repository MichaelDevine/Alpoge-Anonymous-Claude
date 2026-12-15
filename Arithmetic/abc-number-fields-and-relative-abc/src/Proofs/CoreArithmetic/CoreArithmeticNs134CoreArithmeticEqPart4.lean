import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeEqPred42Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem core_arithmetic_eq_lem_16400 {T : Closed2} {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.convexMeasureDef_562 (a.app g S) (a.app g n) = T.convexMeasureDef_562 S n := by
  unfold Closed2.convexMeasureDef_562
  congr 1
  funext φ
  have hX : n ⊓ T.tensorPower (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.submodule_lt_lem_10 _ _ hS)
  simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262]
  rw [← a.tensorPower g _ S hS, ← a.convex_measure_prop_lem_8 g hn (T.submodule_lt_lem_10 _ _ hS)]
  unfold Closed2.IsArtinGaloisLtPred2
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem core_arithmetic_eq_of_prime_lem_78 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (g : SchemesCurvesNs400) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.primePrimeDef_26 q (A.convexMeasureDef_344 g T) (g • n) = A.B.primePrimeDef_26 q T n := by
  unfold CoreArithmeticNs2482.primePrimeDef_26
  rw [← A.B.prop_fld_916 q g Unit T]
  exact core_arithmetic_eq_lem_16400 (A.B.polynomial_rings_eq_of_mvpoly_poly_lem_238 q) g (A.B.prop_fld_224 q T).1.1 ((A.mvpoly_poly_coeff_ne_zero_lem q).T.prop_fld_1106 _ n.pt.2)

theorem log_eq_lem_72 : IsPrimeEqPred42 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [ConvexMeasureReductionNs.MatrixLinearNs1182, ConvexMeasureReductionNs.MatrixLinearNs1182, A.convex_measure_eq_lem_1986 g hT, core_arithmetic_eq_of_prime_lem_78]
  · rw [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.logPrimeDef_12]
    change A.D (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) - Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) (g • n) = _
    rw [A.convex_measure_eq_lem_2552 g hy, (A.convex_measure_eq_lem_3856 q g y y n).2]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
