module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part3
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {I : Type} {M : I → CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def matrixDef_70 (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem convex_measure_iff_lem_340 {S : ∀ i, (M i).Sub ι} {x} : x ∈ matrixDef_70 S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def IsTensorLiouvilleIffPred4 (S : ∀ i, (M i).Sub ι) : (CoreArithmeticNs170.coreArithmeticDef_34 M).Sub ι := ⟨matrixDef_70 S, S, fun _ => convex_measure_iff_lem_340⟩
omit [Fintype ι] in
theorem tensor_liouville_iff_lem_22 {S : ∀ i, (M i).Sub ι} {x} : x ∈ (IsTensorLiouvilleIffPred4 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  convex_measure_iff_lem_340
end CoreArithmeticNs170

namespace ConvexMeasureNs826.TensorLiouvilleNs12
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{u} R}
  {N : ConvexMeasureNs826.{u} R}
  (U : TensorLiouvilleNs12 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def IsTensorLiouvillePropPred (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.IsSubmoduleIffPred
  map_sup' := U.convex_measure_eq_lem_4752
  map_inf' := U.convex_measure_eq_lem_2728
  map_top' := U.tensor_liouville_eq_lem_266
  map_bot' := U.tensor_liouville_exists_lem_110
theorem tensor_liouville_eq_lem_430 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.IsSubmoduleIffPred (fun i => ⨅ j, S j i) = ⨅ j, U.IsSubmoduleIffPred (S j) := by
  have e : (fun i => ⨅ j, S j i) = ⨅ j, S j := by ext1 i; rw [iInf_apply]
  rw [e, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.IsTensorLiouvillePropPred ι) Finset.univ S
theorem tensor_liouville_eq_lem_478 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.IsSubmoduleIffPred (fun i => ⨆ j, S j i) = ⨆ j, U.IsSubmoduleIffPred (S j) := by
  have e : (fun i => ⨆ j, S j i) = ⨆ j, S j := by ext1 i; rw [iSup_apply]
  rw [e, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.IsTensorLiouvillePropPred ι) Finset.univ S
def tensorLiouvilleDef_36 {C : ℝ} (hC : ∀ i, (M i).mass_2 ≤ C) :
    CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.IsTensorLiouvillePropPred Unit).toLatticeHom
  surj := (U.tensorLiouvilleDef_124 Unit).surj
  prop_fld_402 := (U.tensorLiouvilleDef_124 Unit).prop_fld_402
  bdd := (U.tensorLiouvilleDef_124 Unit).bdd
end ConvexMeasureNs826.TensorLiouvilleNs12

end PlacedTensorLiouville
