import Proofs.WittSubspace.WittSubspaceNs66AtPrimeWittSubspaceAtPart2
import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202Part2
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic850Part3
import Proofs.PolynomialRings.Arithmetic2PrimitiveElementConstant

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

def IsCoreArithmeticEqPred238 : Prop := MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850) → IsCardLePred122 blockSize →
  MatrixLinearNs1300 IsWittSubspaceLePred112
def IsCoreArithmeticEqPred1618 : Prop := WittSubspaceNs48.IsWittPrimeCoeffExistsPred2 → PolynomialRingsNs1992.PolynomialRingsNs1714 → ∀ a G G', CoreArithmeticNs24 a G G' → IsMvpolyPolyPrimeExistsPred68 a G'

def artinGaloisDef_40 (a i : ℕ) : ℕ → ℕ := (coreArithmeticDef_1626 a)^[9 ^ i]

variable {a i j : ℕ}

theorem convex_measure_le_lem_3640 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) {G : ℕ → ℕ} (h : ∀ b, artinGaloisDef_40 a (i + 1) b ≤ G b) : CoreArithmeticNs24 a (artinGaloisDef_40 a i) G :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 _ (witt_subspace_eq_of_mvpoly_poly_lem_350 a).1).2.2.2 i G h

theorem core_arithmetic_eq_lem_17012 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (h : i < j := by norm_num) : CoreArithmeticNs24 a (artinGaloisDef_40 a i) (artinGaloisDef_40 a j) :=
  convex_measure_le_lem_3640 witt_subspace_eq_of_mvpoly_poly_lem_350 fun b => ((witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 _ (witt_subspace_eq_of_mvpoly_poly_lem_350 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure WittSubspaceStruct28 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296
  abelian_heights_le_lem_190 : IsWittSubspaceLePred74
  core_arithmetic_prop_lem_3652 : CombinatoricsGraphNs718
  abelian_heights_prop_lem_146 : IsCoreArithmeticEqPred238
  wide : IsWittSubspaceEqPred780
  core_arithmetic_prop_lem_2590 : IsWittSubspaceLePred122
  computable_eq_lem_998 : PolynomialRingsNs1112
  nat_deg_ne_zero_of_coeff_lem : IsWittSubspaceEqPred180
  root : IsWittSubspaceEqPred502
  trace : IsWittSubspaceEqPred1424
  core_arithmetic_eq_lem_21702 : IsWittSubspaceEqPred996
  cover : IsWittSubspaceEqPred794
  combinatorics_graph_eq_lem_238 : IsCoreArithmeticEqPred1618
  mvpolyPolyDef_1202 : WittSubspaceReductionNs
  vanishing : WittPrimeInjStruct
  components : MatrixLinearNs1894
  one : IsWittSubspaceEqPred674
  norm : WittSubspaceDegreesNs8
  taylor : IsWittSubspaceEqPred246
  family : IsWittSubspaceEqPred706
  val_fld_4954 : MatrixLinearNs1300 IsWittPrimeExistsPred
  formula : IsWittSubspaceEqPred558

theorem witt_subspace_prop_lem_432 (s : WittSubspaceStruct28)
    (abelian_heights_prop_lem_146 : MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (EffectiveAbcEngine.coreArithmeticDef_2280 EffectiveAbcEngine.coreArithmeticDef_850)) (pass : IsCardLePred122 blockSize)
    (clear : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (elim : PolynomialRingsNs1992.PolynomialRingsNs1714) (lifts : IsMvpolyPolyIdealLtPred4) (sizes : CoreArithmeticNs174.InfPlaceFinPlaceLogHeightStruct) (a : ℕ) :
    CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a) := by
  have up : ∀ i j, i < j → CoreArithmeticNs24 a (artinGaloisDef_40 a i) (artinGaloisDef_40 a j) := fun _ _ h => core_arithmetic_eq_lem_17012 s.witt_subspace_eq_of_mvpoly_poly_lem_350 h
  have leaf : ∀ {P}, MatrixLinearNs1300 P → ∀ j, P (artinGaloisDef_40 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have submodule_mem_lem_284 : ∀ b Q, artinGaloisDef_40 a 2 (b + Q) ≤ (Q + 2) ^ artinGaloisDef_40 a 2 b := fun b Q => by
    have := s.abelian_heights_le_lem_190 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.abelian_heights_prop_lem_146 abelian_heights_prop_lem_146 pass) 0)
  have st := s.core_arithmetic_prop_lem_2590 a _ _ (up 2 3 (by norm_num)) submodule_mem_lem_284 wi (leaf s.core_arithmetic_prop_lem_3652.algebra 1) (leaf s.core_arithmetic_prop_lem_3652.short 1)
    (leaf s.core_arithmetic_prop_lem_3652.mvpolyPolyDef_276 1)
  have matrix_eq_lem_2602 := s.computable_eq_lem_998 a _ _ (up 3 4 (by norm_num)) (leaf s.core_arithmetic_prop_lem_3652.witt_mvpoly_poly_le_lem_6 2) (leaf s.core_arithmetic_prop_lem_3652.mvpolyPolyDef_276 2) st
  have mvpoly_poly_tot_deg_exists_lem_18 := s.nat_deg_ne_zero_of_coeff_lem a _ _ (up 4 5 (by norm_num)) matrix_eq_lem_2602 (leaf s.core_arithmetic_prop_lem_3652.merge 3) (leaf s.core_arithmetic_prop_lem_3652.mvpolyPolyDef_368 3)
    (leaf s.core_arithmetic_prop_lem_3652.input 3) (leaf s.core_arithmetic_prop_lem_3652.mvpolyPolyDef_276 3) (leaf s.core_arithmetic_prop_lem_3652.height 3)
  have convexMeasureDef_652 := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.core_arithmetic_eq_lem_21702 a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) convexMeasureDef_652)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.core_arithmetic_prop_lem_3652.weights 4) (leaf s.core_arithmetic_prop_lem_3652.base 4) de mvpoly_poly_tot_deg_exists_lem_18
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.mvpolyPolyDef_1202 a _ _ (up 1 3 (by norm_num)) convexMeasureDef_652)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.mvpolyPolyDef_1202 a _ _ (up 1 2 (by norm_num)) convexMeasureDef_652))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.core_arithmetic_prop_lem_3652.wittWittDef_4 0))
    (s.combinatorics_graph_eq_lem_238 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (convex_measure_le_lem_3640 s.witt_subspace_eq_of_mvpoly_poly_lem_350 h) fa (leaf s.val_fld_4954 5) pr

theorem core_arithmetic_prop_lem_1440 (initial : IsPrimeEqPred86) (linear : IsWittTeichmullerMvpolyEqPred) (IsPolynomialRingsLePred192 : CoreArithmeticNs3920)
    (wittWittDef_4 : IsWittSubspaceEqPred348) (h_step_hyp_60470 : IsWittSubspaceEqPred846) (core_arithmetic_eq_lem_2864 : IsCoreArithmeticEqPred1314) (order : IsWittSubspaceEqPred882)
    (artin_galois_eq_lem_7100 : IsWittSubspaceEqPred1086) (tensor : IsWittSubspaceEqPred456) : WittSubspaceWeightNs4 ∧ WittSubspaceHelpersNs :=
  ⟨h_step_hyp_60470 (wittWittDef_4 linear),
    tensor (core_arithmetic_eq_lem_2864 linear initial) (order linear initial (wittWittDef_4 linear)) IsPolynomialRingsLePred192 (artin_galois_eq_lem_7100 linear initial)⟩

end Arithmetic2.V.WittSubspaceNs66
