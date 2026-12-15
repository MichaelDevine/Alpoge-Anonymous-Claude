module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part4
import Proofs.TensorLiouville.TensorLiouvilleNs150TendstoEq2Part2
import Proofs.MatrixLinear.TensorLiouvilleNs150AbsLt456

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
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      matrixLinearDef_900 (M := N) (hom.app ι A) = tendstoDef_26 𝒰 fun i => matrixLinearDef_900 (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass_2 ≤ C

private theorem matrix_linear_eq_lem_10816 {I ι : Type} {M : I → CoreArithmeticNs170.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (CoreArithmeticNs170.coreArithmeticDef_34 M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = CoreArithmeticNs170.IsSubmoduleIffPred52 S :=
  CoreArithmeticNs170.Sub.ext fun x => by rw [h, CoreArithmeticNs170.submodule_iff_lem_84]

theorem tensor_liouville_exists_lem_48 {I : Type} (𝒰 : Ultrafilter I) (M : I → ConvexMeasureNs826.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass_2 ≤ C) : ∃ N, Nonempty (TensorLiouvilleNs12 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := TensorLiouvilleNs150.tendsto_surj_exists_lem 𝒰 (fun i => (M i).toCoreArithmeticNs3730)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [CoreArithmeticNs170.matrix_linear_eq_lem_4438, CoreArithmeticNs170.matrix_eq_lem_1068, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968] at key
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key ?_)
    exact h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal hi)
  let N' : ConvexMeasureNs826.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, prop_fld_1656 := fun ι _ S A hA => ?_, bdd := ⟨C, h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [CoreArithmeticNs170.matrix_eq_lem_1068, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968, ← matrix_linear_eq_lem_10816 hA] at key
  exact (tensor_liouville_eq_lem_350 ((ENNReal.tendsto_toReal (core_arithmetic_ne_of_matrix_lem (M := N') _ _)).comp key)).symm

theorem ConvexMeasureStruct94 {I : Type} (𝒰 : Ultrafilter I) (M : I → ConvexMeasureNs826.{u} R) (C : ℝ)
    (h : ∀ i, (M i).mass_2 ≤ C) :
    ∃ N, Nonempty (TensorLiouvilleNs12 𝒰 M N) :=
  tensor_liouville_exists_lem_48 𝒰 M C (Filter.Eventually.of_forall h)

theorem tendsto_surj_exists_lem_2 {I : Type} (𝒰 : Ultrafilter I) (M : I → CoreArithmeticNs3730.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)) (φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact TensorLiouvilleNs150.tendsto_surj_exists_lem 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

theorem surj_iff_lem_18 {I : Type} (𝒰 : Ultrafilter I) (M : I → CoreArithmeticNs3730.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CoreArithmeticNs3872.{u} R) (φ : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Hom N.toCoreArithmeticNs170),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) (A B : (CoreArithmeticNs170.coreArithmeticDef_34 fun i => (M i).toCoreArithmeticNs170).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := tendsto_surj_exists_lem_2 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => matrix_linear_eq_lem_10816 hA ▸ matrix_linear_eq_lem_10816 hB ▸ hlim ι S T⟩

namespace TensorLiouvilleNs12
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → ConvexMeasureNs826.{u} R} {N : ConvexMeasureNs826.{u} R} (U : TensorLiouvilleNs12 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def IsSubmoduleIffPred (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S)
theorem surj_eq_lem_26 (S : ∀ i, (M i).Sub ι) : matrixLinearDef_900 (U.IsSubmoduleIffPred S) = tendstoDef_26 𝒰 fun i => matrixLinearDef_900 (S i) :=
  U.prop_fld_1656 ι S _ fun _ => CoreArithmeticNs170.submodule_iff_lem_84
theorem surj_eq_lem_48 : Function.Surjective (U.IsSubmoduleIffPred : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨CoreArithmeticNs170.matrixLinearDef_948 A, by rw [IsSubmoduleIffPred, CoreArithmeticNs170.matrix_linear_eq_lem_6486]⟩
theorem convex_measure_eq_lem_2728 (S T : ∀ i, (M i).Sub ι) : U.IsSubmoduleIffPred (S ⊓ T) = U.IsSubmoduleIffPred S ⊓ U.IsSubmoduleIffPred T := by
  rw [IsSubmoduleIffPred, CoreArithmeticNs170.matrix_linear_eq_lem_8580, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646]; rfl
theorem convex_measure_eq_lem_4752 (S T : ∀ i, (M i).Sub ι) : U.IsSubmoduleIffPred (S ⊔ T) = U.IsSubmoduleIffPred S ⊔ U.IsSubmoduleIffPred T := by
  rw [IsSubmoduleIffPred, CoreArithmeticNs170.matrix_linear_eq_lem_7894, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716]; rfl
theorem tensor_liouville_eq_lem_266 : U.IsSubmoduleIffPred (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [IsSubmoduleIffPred, CoreArithmeticNs170.matrix_linear_eq_lem_4438, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]
theorem tensor_liouville_exists_lem_110 : U.IsSubmoduleIffPred (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [IsSubmoduleIffPred, CoreArithmeticNs170.matrix_eq_lem_1068, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
theorem matrix_eq_lem_580 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.IsSubmoduleIffPred (fun i => (S i).map t) = (U.IsSubmoduleIffPred S).map t := by
  rw [IsSubmoduleIffPred, IsSubmoduleIffPred, CoreArithmeticNs170.matrix_eq_lem_1476, U.hom.core_arithmetic_eq_lem_4674]
theorem tensor_liouville_eq_of_matrix_lem_16 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.IsSubmoduleIffPred (fun i => (S i).tensorLiouvilleDef_10 t) = (U.IsSubmoduleIffPred S).tensorLiouvilleDef_10 t := by
  rw [IsSubmoduleIffPred, IsSubmoduleIffPred, CoreArithmeticNs170.matrix_linear_eq_of_matrix_lem_1148, U.hom.matrix_fld_26]
theorem tensor_liouville_eq_lem_864 (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.IsSubmoduleIffPred (fun i => (S i).convex_measure_eq_lem_4092 (T i)) = (U.IsSubmoduleIffPred S).convex_measure_eq_lem_4092 (U.IsSubmoduleIffPred T) := by
  rw [IsSubmoduleIffPred, IsSubmoduleIffPred, IsSubmoduleIffPred, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1308]
  exact congrArg _ (CoreArithmeticNs170.Sub.ext fun x => by simp only [CoreArithmeticNs170.submodule_iff_lem_84, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, forall_and])
theorem tensor_liouville_eventually_lem_64 (S : ∀ i, (M i).Sub Unit) : U.IsSubmoduleIffPred (fun i => (S i).pow ι) = (U.IsSubmoduleIffPred S).pow ι := by
  rw [IsSubmoduleIffPred, IsSubmoduleIffPred, TensorLiouvilleNs150.abs_lt_lem_456, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_890]
include U in
theorem tensor_liouville_eventually_lem_90 (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), PlacedTensorLiouville.mass_2 ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [card_lt_lem_30]; gcongr⟩
def tensorLiouvilleDef_124 (ι : Type) [Fintype ι] : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.IsSubmoduleIffPred, map_sup' := U.convex_measure_eq_lem_4752, map_inf' := U.convex_measure_eq_lem_2728 }
  surj := U.surj_eq_lem_48
  prop_fld_402 := fun a => (convex_measure_eq_lem_1920 _).trans (U.surj_eq_lem_26 a)
  bdd := U.tensor_liouville_eventually_lem_90 ι
@[simp] theorem mono_eq_lem_128 (S : ∀ i, (M i).Sub ι) : (U.tensorLiouvilleDef_124 ι).cls S = U.IsSubmoduleIffPred S := rfl
theorem mono_eventually_lem_4 : Monotone (U.IsSubmoduleIffPred (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (CoreArithmeticNs170.matrix_linear_iff_lem_296.2 h)
theorem core_arithmetic_eq_lem_25524 {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.IsSubmoduleIffPred S = U.IsSubmoduleIffPred T :=
  (U.tensorLiouvilleDef_124 ι).core_arithmetic_eq_lem_25524 h
include U in
theorem tendsto_eq_lem_452 : Tendsto (fun i => (M i).mass_2) 𝒰 (𝓝 N.mass_2) := by
  simpa only [sum_mem_lem_2074] using (U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_452
end TensorLiouvilleNs12
end ConvexMeasureNs826

end PlacedTensorLiouville
