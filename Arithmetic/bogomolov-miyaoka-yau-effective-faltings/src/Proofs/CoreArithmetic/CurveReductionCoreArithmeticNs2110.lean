module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

noncomputable section

open Polynomial

namespace Arithmetic2.CurveReduction

abbrev CoreArithmeticNs2110 (ι : Type) : Type := ι × ι × ι × ι

abbrev CoreArithmeticStruct4 (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev IsCoreArithmeticEqPred1034 (Q : Set (CoreArithmeticNs2110 ι)) (v : CoreArithmeticStruct4 ι) : Prop := WittSubspaceNs32.ComplexAnalyticNs64 Q v.1.1 v.1.2.1 v.1.2.2

abbrev coreArithmeticDef_1456 [Fintype ι] {R : Type} [CommRing R] (r : CoreArithmeticNs2110 ι → R) (v : CoreArithmeticStruct4 ι) : R[X] :=
  WittSubspaceNs32.mvpolyPolyCoeffDef_46 r v.1.1 v.1.2.1 v.1.2.2

theorem core_arithmetic_eq_lem_17196 [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : CoreArithmeticNs2110 ι → R) (v : CoreArithmeticStruct4 ι) : coreArithmeticDef_1456 (fun q => f (r q)) v = (coreArithmeticDef_1456 r v).map f := by
  simp only [coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46, WittSubspaceNs32.wittSubspaceDef_452, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem core_arithmetic_exists_of_card_lem {Q : Set (CoreArithmeticNs2110 ι)} {A : Finset ι} {i : ι} (h : WittSubspaceNs32.ArtinGaloisNs2378 Q A i) (hA : 2 ≤ A.card) :
    ∃ v, IsCoreArithmeticEqPred1034 Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure CoreArithmeticStruct80 : Prop where
  val_fld_4042 : WittSubspaceNs32.IsWittPrimeInjEqPred
  val_fld_1076 : WittSubspaceNs32.IsWittPrimeCoeffNeZeroPred8
  val_fld_2788 : WittSubspaceNs32.InjStruct48
  val_fld_5848 : WittSubspaceNs32.InjCardStruct4
  val_fld_1506 : WittSubspaceNs32.IsLogAbsExistsPred6
  val_fld_2396 : WittSubspaceNs32.InfPlaceFinPlaceLogHeightStruct8
  val_fld_6266 : WittSubspaceNs32.IsWittSubspaceEqPred432

end Arithmetic2.CurveReduction
