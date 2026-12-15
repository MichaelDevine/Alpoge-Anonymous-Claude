import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

section h_step_hyp_19464
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.ConvexMeasureNs1594 Γ) (g : Γ)

theorem core_arithmetic_eq_lem_25360 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.convexMeasureDef_562 (a.app g S) (a.app g n) = T.convexMeasureDef_562 S n := by
  unfold Closed2.convexMeasureDef_562
  congr 1
  funext φ
  simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262]
  have hp : T.tensorPower (-φ) S ∈ T.C Unit := T.submodule_lt_lem_10 _ _ hS
  have hi : n ⊓ T.tensorPower (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.tensorPower g (-φ) S hS, ← a.convex_measure_prop_lem_8 g hn hp]
  unfold Closed2.IsArtinGaloisLtPred2
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem core_arithmetic_mem_lem_92 {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.IsWittSubspaceLePred2 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end h_step_hyp_19464

theorem prime_mem_lem_48 (A : MatrixLinearNs110) (q : Nat.Primes) (S : A.M.Sub Unit) : A.IsPolynomialRingsExistsPred102 q S ∈ (A.pl q).T.C Unit :=
  (A.prop_fld_224 q S).1.1

theorem core_arithmetic_eq_of_prime_lem_84 (A : MatrixLinearNs110) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : A.X q) (S : A.M.Sub Unit) :
    A.primePrimeDef_26 q (convexMeasureDef_344 A g S) (g • n) = A.primePrimeDef_26 q S n := by
  unfold MatrixLinearNs110.primePrimeDef_26 convexMeasureDef_344
  rw [← A.prop_fld_916 q g Unit S]
  exact core_arithmetic_eq_lem_25360 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q) g (prime_mem_lem_48 A q S) ((A.pl q).T.prop_fld_1106 Unit n.pt.2)

theorem core_arithmetic_eq_of_prime_lem_116 (A : MatrixLinearNs110) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) :
    A.suppSumDef q (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) = A.suppSumDef q y z := by
  unfold MatrixLinearNs110.suppSumDef
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toConvexMeasureNs210.convex_measure_eq_lem_4974]
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_2926, ← map_inf, ← A.prop_fld_916 q g Unit]
  have h := core_arithmetic_mem_lem_92 (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q) g s (fun a => A.IsPolynomialRingsExistsPred102 q (y.step a ⊓ z.step (c - a))) fun a =>
      prime_mem_lem_48 A q _
  rw [h.1, (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 q).rel g _ (prime_mem_lem_48 A q _) _ h.2]

theorem core_arithmetic_eq_lem_14496 : PolynomialRingsNs120 := by
  intro A d q g n
  refine ⟨fun S => core_arithmetic_eq_of_prime_lem_84 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      core_arithmetic_eq_of_prime_lem_116 A q g y z⟩
  · unfold MatrixLinearNs1182
    rw [core_arithmetic_eq_of_prime_lem_84, convexMeasureDef_344, d.act g S hS]
  · unfold logPrimeDef_12
    rw [d.convex_measure_eq_lem_2552 g hy, (A.convex_measure_eq_lem_3856 q g y y n).2]

end Arithmetic2.E.PolynomialRingsNs34
