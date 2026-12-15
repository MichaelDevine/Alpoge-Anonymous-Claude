import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

section h_step_hyp_19464
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ)

private theorem core_arithmetic_eq_lem_16400 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.convexMeasureDef_562 (a.app g S) (a.app g n) = T.convexMeasureDef_562 S n := by
  unfold Closed2.convexMeasureDef_562 Closed2.IsArtinGaloisLtPred2
  congr 1
  funext φ
  simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262]
  have hp := T.submodule_lt_lem_10 (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.tensorPower g (-φ) S hS, ← a.convex_measure_prop_lem_8 g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem core_arithmetic_mem_lem_124 {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.IsWittSubspaceLePred2 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem core_arithmetic_eq_lem_8844 (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.coreArithmeticDef_804 φ (a.app g S) = a.app g (T.coreArithmeticDef_804 φ S) := by
  unfold Closed2.coreArithmeticDef_804
  rw [a.sup g _ hS _ (T.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976), a.convex_measure_mem_lem_80]

end h_step_hyp_19464

private theorem convex_measure_le_lem_2116 (A : MatrixLinearNs110) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.IsPolynomialRingsExistsPred102 q S ∈ (A.pl q).T.C Unit :=
  (A.prop_fld_224 q S).1.1

private theorem core_arithmetic_eq_of_prime_lem_102 (A : MatrixLinearNs110) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : A.X q)
    (S : A.M.Sub Unit) : A.primePrimeDef_26 q (primeDef_246 A g S) (g • n) = A.primePrimeDef_26 q S n := by
  unfold MatrixLinearNs110.primePrimeDef_26 primeDef_246
  rw [← A.prop_fld_916 q g Unit S]
  exact core_arithmetic_eq_lem_16400 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q) g (convex_measure_le_lem_2116 A q S) ((A.pl q).T.prop_fld_1106 Unit n.pt.2)

private theorem core_arithmetic_eq_of_prime_lem_66 (A : MatrixLinearNs110) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) :
    A.suppSumDef q (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) = A.suppSumDef q y z := by
  unfold MatrixLinearNs110.suppSumDef
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toConvexMeasureNs210.convex_measure_eq_lem_4974]
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_2926, ← map_inf, ← A.prop_fld_916 q g Unit]
  have h := core_arithmetic_mem_lem_124 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q) g s (fun a => A.IsPolynomialRingsExistsPred102 q (y.step a ⊓ z.step (c - a)))
    fun _ => convex_measure_le_lem_2116 A q _
  rw [h.1, (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q).rel g _ (convex_measure_le_lem_2116 A q _) _ h.2]

theorem prime_eq_lem_146 : IsPrimeEqPred94 := by
  intro A d q g n
  refine ⟨core_arithmetic_eq_of_prime_lem_102 A q g n, fun S hS => ?_, fun y hy => ?_, core_arithmetic_eq_of_prime_lem_66 A q g⟩
  · rw [logPrimeDef_4, logPrimeDef_4, core_arithmetic_eq_of_prime_lem_102, primeDef_246, d.act g S hS]
  · rw [logPrimePrimeDef, logPrimePrimeDef, d.convex_measure_eq_lem_2552 g hy, (A.convex_measure_eq_lem_3856 q g y y n).2]

private theorem core_arithmetic_eq_of_prime_lem_40 (A : MatrixLinearNs110) (ℓ : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ (primeDef_246 A g U) (primeDef_246 A g U') =
      CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ φ U U' := by
  have hU' := convex_measure_le_lem_2116 A ℓ U'
  have hW : (A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.submodule_lt_lem_10 _ _ Closed2.convex_measure_le_lem_3976)
  unfold CoreArithmeticNs3746.coreArithmeticDef_2672 primeDef_246
  rw [← A.prop_fld_916 ℓ g Unit U, ← A.prop_fld_916 ℓ g Unit U', core_arithmetic_eq_lem_8844 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ) g φ hU',
    (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).rel g _ (convex_measure_le_lem_2116 A ℓ U) _ hW]

theorem core_arithmetic_eq_lem_3624 : IsCoreArithmeticEqPred2418 := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [core_arithmetic_eq_of_prime_lem_40]

end ExplicitBounds.CoreArithmeticNs2618
