module

public import Proofs.CoreArithmetic.ArtinGaloisNs1256CoreArithmeticEq
public import Proofs.LinearRecurrence.PolynomialRingsNs260ComputableEq994
public import Proofs.CoreArithmetic.PolynomialRingsNs1904CoreArithmeticEqPart2
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceEqPart2
public import Proofs.CoreArithmetic.PolynomialRingsNs1904CoreArithmeticLe
public import Proofs.PolynomialRings.PolynomialRingsNs1904MvpolyPolyLe
public import Proofs.MatrixLinear.PolynomialRingsNs1904MatrixLinear758
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsInj
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1904TotDegLe
public import Proofs.CoreArithmetic.PolynomialRingsNs1904CoreArithmeticEq
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsLe
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart5
public import Proofs.CoreArithmetic.CoreArithmeticNs58CoreArithmetic3140
public import Proofs.LinearRecurrence.CoreArithmeticNs58LinearRecurrenceEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1572
public import Proofs.LinearRecurrence.AbelianHeightsLinearRecurrenceEqPart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticPred64

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

theorem core_arithmetic_lt_lem_672 : CoreArithmeticNs58.IsPolynomialRingsLtPred80 (fun g => 4 * combinatoricsGraphDef_658 g) IsLogAbsLePred := by
  intro g
  have hpos : 0 < combinatoricsGraphDef_658 g := by unfold combinatoricsGraphDef_658 combinatoricsGraphDef_54; positivity
  refine ⟨by positivity, dvd_mul_right 4 _, fun M hM hdvd d F hF h => ?_⟩
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  have hle : combinatoricsGraphDef_658 g ≤ M := (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_of_dvd hM hdvd)
  exact matrix_linear_eq_zero_lem_422 (linear_recurrence_prop_lem_56 hM h4 hle) d F hF h

def coreArithmeticDef_2010 (g : ℕ) : ℕ := computableDef_18 g * (4 * combinatoricsGraphDef_658 g * (4 * combinatoricsGraphDef_658 (g + 1)))

def coreArithmeticDef_2678 (g M : ℕ) : ℕ := sumDef_410 (CoreArithmeticNs58.sumDef_392 IsLogAbsLePred) (g + M)

theorem computable_eq_lem_66 (size : ∀ G G', CoreArithmeticNs78 3 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G') (hn : PolynomialRingsNs10.IsArtinGaloisEqPred1960) :
    IsWittSubspaceExistsPred166 coreArithmeticDef_2010 coreArithmeticDef_2678 coreArithmeticDef_2678 (fun g M _ => 2 * coreArithmeticDef_2678 g M) ∧
      Computable (sumDef_410 (CoreArithmeticNs58.sumDef_392 IsLogAbsLePred)) :=
  (core_arithmetic_prop_lem_2962 (core_arithmetic_eq_lem_14920 size hn Arithmetic2.PolynomialRingsNs260.linear_recurrence_eq_lem_118) Arithmetic2.PolynomialRingsNs260.linear_recurrence_eq_lem_118 matrix_linear_le_lem_2168 polynomial_rings_eq_lem_3082 polynomial_rings_eq_lem_3988 polynomial_rings_eq_lem_1972
    witt_subspace_eq_lem_3186 core_arithmetic_eq_lem_18524 polynomial_rings_eq_lem_3944 polynomial_rings_eq_lem_3270 submoduleSubmoduleDef core_arithmetic_eq_lem_10214 computableDef_18 _ _ core_arithmetic_le_lem_2592
    (CoreArithmeticNs58.core_arithmetic_prop_lem_438 core_arithmetic_lt_lem_672)).imp_right
      fun h => h CoreArithmeticNs58.computable_sum_mem_lem_6

theorem computable_eq_lem_910 : Computable coreArithmeticDef_2010 :=
  Primrec.nat_mul.to_comp.comp computable_le_lem_20 (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) computable_le_lem_18)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4) (computable_le_lem_18.comp Computable.succ)))

theorem core_arithmetic_prop_lem_1730 (size : ∀ G G', CoreArithmeticNs78 3 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G') (hn : PolynomialRingsNs10.IsArtinGaloisEqPred1960) :
    IsComputableExistsPred126 := by
  obtain ⟨h, hc⟩ := computable_eq_lem_66 size hn
  have hb : Computable₂ coreArithmeticDef_2678 := hc.comp Primrec.nat_add.to_comp
  exact ⟨coreArithmeticDef_2010, coreArithmeticDef_2678, coreArithmeticDef_2678, fun g M _ => 2 * coreArithmeticDef_2678 g M, computable_eq_lem_910,
    hb, hb, Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hb.comp Computable.fst (Computable.fst.comp Computable.snd)), h⟩

theorem core_arithmetic_eq_lem_13654 : IsWittSubspaceLePred126 computableDef_18 := fun g hg =>
  ⟨by unfold computableDef_18; omega, fun M hM hdvd =>
    (linear_recurrence_exists_lem_18 g hg M hM
      ((by unfold computableDef_18; omega : combinatoricsGraphDef_658 g ≤ computableDef_18 g).trans (Nat.le_of_dvd hM hdvd))
      ((Dvd.intro _ rfl).trans hdvd)).2.2.1⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
