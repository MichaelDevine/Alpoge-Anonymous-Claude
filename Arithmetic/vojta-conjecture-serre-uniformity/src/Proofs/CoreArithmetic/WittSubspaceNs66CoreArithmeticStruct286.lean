import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart4
import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceStruct86

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm

structure CoreArithmeticStruct286 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296
  height : MatrixLinearNs1300 IsSumLePred28
  root : MatrixLinearNs1300 Lang.AbelianHeightsNs158
  kernel : MatrixLinearNs1300 PolynomialRingsNs1506
  inverse : MatrixLinearNs1300 PolynomialRingsNs1234
  parameters : IsPolynomialRingsEqPred690
  factor : IsPolynomialRingsEqPred1302
  generator : PolynomialRingsNs626
  model : IsPolynomialRingsEqPred744

structure DegStruct6 : Prop where
  linear : PolynomialRingsNs86.MatrixLinearPolyNs
  relation : PolynomialRingsNs86.MatrixLinearNs2308
  zeros : PolynomialRingsNs86.IsMatrixLinearEqPred600
  rank : PolynomialRingsNs86.IsMatrixLinearEqPred666
  small : PolynomialRingsNs86.IsMatrixLinearEqPred638
  transfer : PolynomialRingsNs86.IsCoreArithmeticEqPred906
  degree : IsPolynomialRingsEqPred472
  witness : IsPolynomialRingsEqPred894
  absDef_402 : IsPolynomialRingsEqPred1338
  traces : FinrankCardCoeffStruct2
  deriv_sum_eq_of_analytic_lem : PolynomialRingsNs2264
  fields : PolynomialRingsNs1542

structure CoreArithmeticStruct380 : Prop where
  tangent : MatrixLinearNs1300 IsMvpolyPolyCardLePred28
  next : IsWittSubspaceEqPred542
  val_fld_32 : AbelianHeightsNs422
  val_fld_6622 : AbelianHeightsNs290
  wittSubspaceDef_534 : WittSubspaceNs732
  convexMeasureDef_208 : MvpolyPolyTotDegStruct24
  matrix_linear_le_lem_2140 : IsWittSubspaceLePred202
  frames : WittSubspaceNs790
  sum_eq_lem_2612 : IsWittSubspaceEqPred582

variable (s : CoreArithmeticStruct286) (a : ℕ)
include s

theorem core_arithmetic_eq_lem_11902 {P : (ℕ → ℕ) → Prop} (h : MatrixLinearNs1300 P) (j : ℕ) : P (artinGaloisDef_40 a (j + 1)) :=
  h a _ _ (core_arithmetic_eq_lem_17012 s.witt_subspace_eq_of_mvpoly_poly_lem_350 j.succ_pos)

theorem core_arithmetic_eq_lem_9884 (j : ℕ) : PolynomialRingsNs1758 a (artinGaloisDef_40 a (j + 2)) :=
  s.parameters a _ _ (core_arithmetic_eq_lem_17012 (i := 1) s.witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega)) (core_arithmetic_eq_lem_11902 s a s.kernel 0)

theorem core_arithmetic_eq_lem_5068 : AbelianHeightsNs20 a (artinGaloisDef_40 a 3) :=
  s.generator a _ _ (core_arithmetic_eq_lem_17012 (i := 2) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.height 1) (core_arithmetic_eq_lem_9884 s a 0)
    (s.factor a _ _ (core_arithmetic_eq_lem_17012 (i := 1) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.root 0) (core_arithmetic_eq_lem_11902 s a s.height 0))

theorem core_arithmetic_eq_lem_18778 (lift : MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24) (free : ArtinGaloisNs3096.ArtinGaloisStruct378)
    (covers : ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8) : CoreArithmeticNs3494 (artinGaloisDef_40 a 4) (IsMvpolyPolySumNeZeroPred8 a) := fun _ h =>
  s.model lift free covers a _ _ (convex_measure_le_lem_3640 s.witt_subspace_eq_of_mvpoly_poly_lem_350 h) (core_arithmetic_eq_lem_11902 s a s.height 2) (core_arithmetic_eq_lem_9884 s a 1)
    (core_arithmetic_eq_lem_5068 s a) (core_arithmetic_eq_lem_11902 s a s.inverse 2)

theorem core_arithmetic_eq_lem_19940 (t : DegStruct6) (lift : MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24) (minpoly : PolynomialRingsNs10.MvpolyPolyCoeffStruct20)
    (place : MatrixLinearNs2526.PolynomialRingsStruct376) (core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) :
    AbelianHeightsNs502 a (artinGaloisDef_40 a 9) fun g => 2 ^ artinGaloisDef_40 a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have absDef_402 := t.absDef_402 a _ _ (core_arithmetic_eq_lem_17012 (i := 0) (j := 4) s.witt_subspace_eq_of_mvpoly_poly_lem_350)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (core_arithmetic_eq_lem_17012 (i := 4) s.witt_subspace_eq_of_mvpoly_poly_lem_350)
    (t.deriv_sum_eq_of_analytic_lem lift a _ _ (core_arithmetic_eq_lem_17012 (i := 3) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.height 2) (core_arithmetic_eq_lem_9884 s a 1)
      (core_arithmetic_eq_lem_5068 s a) (core_arithmetic_eq_lem_11902 s a s.inverse 2))
    (t.witness place core_arithmetic_eq_lem_14346 ext a _ _ (core_arithmetic_eq_lem_17012 (i := 1) s.witt_subspace_eq_of_mvpoly_poly_lem_350)
      (t.degree t.linear minpoly a _ _ (core_arithmetic_eq_lem_17012 (i := 0) s.witt_subspace_eq_of_mvpoly_poly_lem_350))) absDef_402.1 absDef_402.2

theorem core_arithmetic_prop_lem_380 (u : CoreArithmeticStruct380) (cut : PolynomialRingsNs70.CutOutInWeight) (IsDisjointAbsPrimeEventuallyPred : MatrixLinearNs1664.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2)
    (rankOne : MatrixLinearNs1664.TensorLiouvilleTellNs.CombinatoricsGraphNs708) (le : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4) (gate : ∀ a, TotDegSumStruct a (artinGaloisDef_40 a 9))
    (normal : ∀ a, AbelianHeightsNs502 a (artinGaloisDef_40 a 9) fun g => 2 ^ artinGaloisDef_40 a 9 g) : IsWittSubspaceEqPred1190 ∧ IsWittSubspaceEqPred1576 :=
  have frames := u.frames s.witt_subspace_eq_of_mvpoly_poly_lem_350 le s.height u.tangent (u.wittSubspaceDef_534 IsDisjointAbsPrimeEventuallyPred rankOne) u.convexMeasureDef_208 u.matrix_linear_le_lem_2140 fun a =>
    u.val_fld_6622 a (artinGaloisDef_40 a 9) (core_arithmetic_eq_lem_17012 (j := 10) s.witt_subspace_eq_of_mvpoly_poly_lem_350).1 (normal a) (gate a)
      (u.next cut a _ _ (core_arithmetic_eq_lem_17012 (i := 0) s.witt_subspace_eq_of_mvpoly_poly_lem_350))
      (u.val_fld_32 a _ _ (core_arithmetic_eq_lem_17012 (i := 2) s.witt_subspace_eq_of_mvpoly_poly_lem_350) (core_arithmetic_eq_lem_11902 s a s.root 1) (core_arithmetic_eq_lem_9884 s a 0))
  ⟨frames, u.sum_eq_lem_2612 frames⟩

end Arithmetic2.V.WittSubspaceNs66
