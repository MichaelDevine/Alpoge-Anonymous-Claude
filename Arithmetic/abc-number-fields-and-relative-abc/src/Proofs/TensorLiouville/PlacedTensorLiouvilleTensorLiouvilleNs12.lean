module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part2
import Proofs.TensorLiouville.TensorLiouvilleNs150TendstoEq2
import Proofs.CoreArithmetic.TensorLiouvilleNs150AbsLt456

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
structure TensorLiouvilleNs12 {I : Type} (𝒰 : Ultrafilter I) (M : I → ConvexMeasureNs826.{u} R) (N : ConvexMeasureNs826.{u} R) where
  hom : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  prop_fld_1656 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → matrixLinearDef_900 (M := N) (hom.app ι A) = tendstoDef_26 𝒰 fun i => matrixLinearDef_900 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass_2 ≤ C
theorem tensor_liouville_exists_lem_48 {I : Type} (𝒰 : Ultrafilter I) (M : I → ConvexMeasureNs826.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass_2 ≤ C) : ∃ N, Nonempty (TensorLiouvilleNs12 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := TensorLiouvilleNs150.tendsto_surj_exists_lem 𝒰 (fun i => (M i).toCoreArithmeticNs3730)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have h_step_hyp_27882 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)) ⊥)) := fun ι _ S => by
    simpa only [CoreArithmeticNs170.matrix_eq_lem_1068, φ.matrix_linear_eq_lem_9968, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.matrix_linear_eq_lem_13016, ← CoreArithmeticNs170.matrix_linear_eq_lem_4438]
    exact le_of_tendsto (h_step_hyp_27882 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = CoreArithmeticNs170.IsSubmoduleIffPred52 S := CoreArithmeticNs170.Sub.ext fun x => (hA x).trans CoreArithmeticNs170.submodule_iff_lem_84.symm
  exact (tensor_liouville_eq_lem_350 ((ENNReal.tendsto_toReal (core_arithmetic_ne_of_matrix_lem (M := ⟨N, fin⟩) _ _)).comp (h_step_hyp_27882 ι S))).symm
theorem ConvexMeasureStruct94 {I : Type} (𝒰 : Ultrafilter I) (M : I → ConvexMeasureNs826.{u} R) (C : ℝ) (h : ∀ i, (M i).mass_2 ≤ C) :
    ∃ N, Nonempty (TensorLiouvilleNs12 𝒰 M N) := tensor_liouville_exists_lem_48 𝒰 M C (.of_forall h)
theorem tendsto_surj_exists_lem_2 {I : Type} (𝒰 : Ultrafilter I) (M : I → CoreArithmeticNs3730.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)) (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 T)))) :=
  let ⟨s, hs, empty⟩ := hc
  TensorLiouvilleNs150.tendsto_surj_exists_lem 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem surj_iff_lem_18 {I : Type} (𝒰 : Ultrafilter I) (M : I → CoreArithmeticNs3730.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) (A B : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := tendsto_surj_exists_lem_2 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = CoreArithmeticNs170.IsSubmoduleIffPred52 S from CoreArithmeticNs170.Sub.ext fun x => (hA x).trans CoreArithmeticNs170.submodule_iff_lem_84.symm,
    show B = CoreArithmeticNs170.IsSubmoduleIffPred52 T from CoreArithmeticNs170.Sub.ext fun x => (hB x).trans CoreArithmeticNs170.submodule_iff_lem_84.symm]
  exact h ι S T

namespace TensorLiouvilleNs12
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{u} R} {N : ConvexMeasureNs826.{u} R} (U : TensorLiouvilleNs12 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def IsSubmoduleIffPred (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)
theorem surj_eq_lem_26 (S : ∀ i, (M i).Sub ι) : matrixLinearDef_900 (U.IsSubmoduleIffPred S) = tendstoDef_26 𝒰 fun i => matrixLinearDef_900 (S i) :=
  U.prop_fld_1656 ι S _ fun _ => CoreArithmeticNs170.submodule_iff_lem_84
theorem surj_eq_lem_48 : Function.Surjective (U.IsSubmoduleIffPred : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp CoreArithmeticNs170.bij_eq_lem_42.2
theorem convex_measure_eq_lem_2728 (S T : ∀ i, (M i).Sub ι) : U.IsSubmoduleIffPred (S ⊓ T) = U.IsSubmoduleIffPred S ⊓ U.IsSubmoduleIffPred T :=
  (congrArg _ (CoreArithmeticNs170.matrix_linear_eq_lem_8580 S T)).trans (U.hom.matrix_linear_eq_lem_1646 _ _)
theorem convex_measure_eq_lem_4752 (S T : ∀ i, (M i).Sub ι) : U.IsSubmoduleIffPred (S ⊔ T) = U.IsSubmoduleIffPred S ⊔ U.IsSubmoduleIffPred T :=
  (congrArg _ (CoreArithmeticNs170.matrix_linear_eq_lem_7894 S T)).trans (U.hom.matrix_linear_eq_lem_1716 _ _)
theorem tensor_liouville_eq_lem_266 : U.IsSubmoduleIffPred (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ CoreArithmeticNs170.matrix_linear_eq_lem_4438).trans U.hom.matrix_linear_eq_lem_13016
theorem tensor_liouville_exists_lem_110 : U.IsSubmoduleIffPred (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ CoreArithmeticNs170.matrix_eq_lem_1068).trans U.hom.matrix_linear_eq_lem_9968
theorem matrix_eq_lem_580 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.IsSubmoduleIffPred (fun i => (S i).map t) = (U.IsSubmoduleIffPred S).map t :=
  (congrArg _ (CoreArithmeticNs170.matrix_eq_lem_1476 t S)).trans (U.hom.core_arithmetic_eq_lem_4674 _ _)
theorem tensor_liouville_eq_of_matrix_lem_16 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.IsSubmoduleIffPred (fun i => (S i).tensorLiouvilleDef_10 t) = (U.IsSubmoduleIffPred S).tensorLiouvilleDef_10 t :=
  (congrArg _ (CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1148 t S)).trans (U.hom.matrix_fld_26 _ _)
theorem tensor_liouville_eq_lem_864 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.IsSubmoduleIffPred (fun i => (S i).convex_measure_eq_lem_4092 (T i)) = (U.IsSubmoduleIffPred S).convex_measure_eq_lem_4092 (U.IsSubmoduleIffPred T) := by
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, ← tensor_liouville_eq_of_matrix_lem_16, ← convex_measure_eq_lem_2728]; rfl
theorem tensor_liouville_eventually_lem_64 (S : ∀ i, (M i).Sub Unit) : U.IsSubmoduleIffPred (fun i => (S i).pow ι) = (U.IsSubmoduleIffPred S).pow ι :=
  (congrArg _ (TensorLiouvilleNs150.abs_lt_lem_456 S)).trans (U.hom.matrix_linear_eq_lem_890 _)
include U in
theorem tensor_liouville_eventually_lem_90 (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), PlacedTensorLiouville.mass_2 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [card_lt_lem_30]; gcongr⟩
def tensorLiouvilleDef_124 (ι : Type) [Fintype ι] : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.IsSubmoduleIffPred, map_sup' := U.convex_measure_eq_lem_4752, map_inf' := U.convex_measure_eq_lem_2728 }
  surj := U.surj_eq_lem_48
  prop_fld_402 := U.surj_eq_lem_26
  bdd := U.tensor_liouville_eventually_lem_90 ι
@[simp] theorem mono_eq_lem_128 (S : ∀ i, (M i).Sub ι) : (U.tensorLiouvilleDef_124 ι).cls S = U.IsSubmoduleIffPred S := rfl
theorem mono_eventually_lem_4 : Monotone (U.IsSubmoduleIffPred (ι := ι)) := OrderHomClass.mono (U.tensorLiouvilleDef_124 ι).cls
theorem core_arithmetic_eq_lem_25524 {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.IsSubmoduleIffPred S = U.IsSubmoduleIffPred T :=
  (U.tensorLiouvilleDef_124 ι).core_arithmetic_eq_lem_25524 h
include U in
theorem tendsto_eq_lem_452 : Tendsto (fun i => (M i).mass_2) 𝒰 (𝓝 N.mass_2) := (U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_452
end TensorLiouvilleNs12
end ConvexMeasureNs826

end PlacedTensorLiouville
