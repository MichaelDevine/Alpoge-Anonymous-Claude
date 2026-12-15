module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart27
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs82
import Proofs.TensorLiouville.TensorLiouvilleNs150TensorLiouvilleLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826.TensorLiouvilleNs12
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → ConvexMeasureNs826.{u} R} {N N' : ConvexMeasureNs826.{u} R}
  (U : TensorLiouvilleNs12 𝒰 M N)
open CoreArithmeticNs3666
abbrev convexMeasureDef_2 (x : ∀ i, (M i).F) : N.F := (U.tensorLiouvilleDef_124 Unit).convexMeasureDef_2 x
theorem artin_galois_eq_lem_14 (U' : TensorLiouvilleNs12 𝒰 M' N') (φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170)
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) : ∃ Φ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := CoreArithmeticNs170.Hom.matrix_linear_eq_lem_3654 φ
  have h_step_hyp_13830 : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 S) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.core_arithmetic_prop_lem_28 (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 A
    obtain ⟨T, rfl⟩ := CoreArithmeticNs170.bij_eq_lem_42.2 B
    rw [h_step_hyp_13830, h_step_hyp_13830, TensorLiouvilleNs150.tensor_liouville_eq_lem_712 U U' h e]
  have convex_measure_le_lem_3034 : ∀ ι [Fintype ι] S, Φ.app ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (h_step_hyp_13830 ι S)
  refine ⟨Φ, fun ι _ A => ?_, convex_measure_le_lem_3034⟩
  obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
  rw [convex_measure_le_lem_3034, U'.surj_eq_lem_26, U.surj_eq_lem_26]
  exact tensor_liouville_eq_lem_56 (h.mono fun i hi => hi ι (S i))
theorem convex_measure_eq_lem_5202 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, ConvexMeasureNs1594 (G i) (M i)) : ∃ b : ConvexMeasureNs1594 (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ polynomial_rings_prop_lem_2038 hΦ using fun g : ∀ i, G i =>
    U.artin_galois_eq_lem_14 U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).convex_measure_eq_lem_6806 (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, polynomial_rings_prop_lem_2038⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
  · simp only [hΦ, Pi.one_apply, CoreArithmeticNs170.ConvexMeasureNs1594.one]
  · simp only [hΦ, Pi.mul_apply, CoreArithmeticNs170.ConvexMeasureNs1594.mul]
theorem tensor_liouville_eq_lem_528 {G : Type} [Group G] (a : ∀ i, ConvexMeasureNs1594 G (M i)) : ∃ b : ConvexMeasureNs1594 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.convex_measure_eq_lem_5202 a
  ⟨b.tensorLiouvilleDef_10 (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem tendsto_eq_lem_138 (U' : TensorLiouvilleNs12 𝒰 M' N') (d : ∀ i, ConvexMeasureNs2184 (M i) (M' i)) : ∃ D : ConvexMeasureNs2184 N N',
    ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι (S i) :=
    fun ι _ => ((U.tensorLiouvilleDef_124 ι).convex_measure_eq_lem_2872 (U'.tensorLiouvilleDef_124 ι) (fun i => (d i).matrixLinearDef_1292 ι) 1 (.of_forall fun i =>
      ⟨((d i).matrixLinearDef_1292 ι).mono, fun a b _ => by simp only [convex_measure_eq_lem_1920, ConvexMeasureNs2184.matrix_linear_eq_lem_8036, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
    simp only [hF, surj_eq_lem_26, ConvexMeasureNs2184.matrix_linear_eq_lem_8036]
  · rw [← U.tensor_liouville_eq_lem_266, hF, ← U'.tensor_liouville_eq_lem_266]
    exact congrArg _ (funext fun i => (d i).convex_measure_eq_lem_4392 ι)
  · obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
    rw [← matrix_eq_lem_580, hF, hF, ← matrix_eq_lem_580]
    exact U'.mono_eventually_lem_4 fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
    rw [← tensor_liouville_eq_of_matrix_lem_16, hF, hF, ← tensor_liouville_eq_of_matrix_lem_16]
    exact U'.mono_eventually_lem_4 fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
    obtain ⟨T, rfl⟩ := U.surj_eq_lem_48 B
    simp only [← tensor_liouville_eq_lem_864, hF, ConvexMeasureNs2184.matrix_linear_eq_lem_10316]
theorem tensor_liouville_eq_lem_602 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    matrixLinearDef_900 (U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A) = matrixLinearDef_900 A := by simp only [U.surj_eq_lem_26, ConvexMeasureNs2184.matrix_linear_eq_lem_8036, tensor_liouville_eq_lem_642]
def core_arithmetic_le_of_poly_lem_2 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) : ConvexMeasureNs2184 M₀ N where
  matrixLinearDef_1292 ι _ := ⟨fun A => U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A, fun _ _ h => U.mono_eventually_lem_4 fun i => ((d i).matrixLinearDef_1292 ι).mono h⟩
  matrix_linear_eq_lem_8036 := U.tensor_liouville_eq_lem_602 d
  convex_measure_eq_lem_4392 ι _ := (congrArg U.IsSubmoduleIffPred (funext fun i => (d i).convex_measure_eq_lem_4392 ι)).trans U.tensor_liouville_eq_lem_266
  map_le t A := (U.matrix_eq_lem_580 t _).ge.trans (U.mono_eventually_lem_4 fun i => (d i).map_le t A)
  le_comap t B := (U.mono_eventually_lem_4 fun i => (d i).le_comap t B).trans (U.tensor_liouville_eq_of_matrix_lem_16 t _).le
  matrix_linear_eq_lem_10316 A B := (congrArg U.IsSubmoduleIffPred (funext fun i => (d i).matrix_linear_eq_lem_10316 A B)).trans (U.tensor_liouville_eq_lem_864 _ _)
theorem tensor_liouville_eq_lem_260 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.core_arithmetic_le_of_poly_lem_2 d).matrixLinearDef_1292 ι A = U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A := rfl
theorem tensor_liouville_eq_lem_962 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (x : M₀.F) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (d i).convexMeasureDef_370 x :=
  .tensor_liouville_prop_lem_118 (.of_forall fun i => (d i).convex_measure_eq_lem_4110 x)
theorem tensor_liouville_eq_lem_750 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (x : M₀.F) :
    (U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 x = U.convexMeasureDef_2 fun i => (d i).convexMeasureDef_370 x :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_200 (fun i => (d i).matrixLinearDef_1292 Unit) _ _ _ _ _ (fun _ => rfl) x
theorem tensor_liouville_prop_lem_54 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) {G : Type} [Group G] {a₀ : ConvexMeasureNs1594 G M₀}
    {a : ∀ i, ConvexMeasureNs1594 G (M i)} (h : ∀ i, (d i).IsConvexMeasureLePred124 a₀ (a i)) {b : ConvexMeasureNs1594 G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom g).app ι (S i)) :
    (U.core_arithmetic_le_of_poly_lem_2 d).IsConvexMeasureLePred124 a₀ b := fun g ι _ A => by
  rw [tensor_liouville_eq_lem_260, tensor_liouville_eq_lem_260, hb]; exact congrArg U.IsSubmoduleIffPred (funext fun i => h i g ι A)
def IsTensorLiouvilleEqPred6 {M₀ : ConvexMeasureNs826.{u} R} (φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170) : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170 := U.hom.comp (CoreArithmeticNs170.Hom.matrixLinearDef_1438 φ)
theorem tensor_liouville_eq_lem_454 {M₀ : ConvexMeasureNs826.{u} R} (φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.IsTensorLiouvilleEqPred6 φ).app ι A = U.IsSubmoduleIffPred fun i => (φ i).app ι A := rfl
theorem tensor_liouville_prop_lem_48 {M₀ : ConvexMeasureNs826.{u} R} {φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) : ConvexMeasureNs748 (U.IsTensorLiouvilleEqPred6 φ) := fun ι _ A => by
  rw [tensor_liouville_eq_lem_454, surj_eq_lem_26, tensor_liouville_eq_lem_56 (g := fun _ => matrixLinearDef_900 A) (h.mono fun _ e => e ι A), tensor_liouville_eq_lem_642]
theorem tensor_liouville_eq_lem_834 (U' : TensorLiouvilleNs12 𝒰 M' N') (d : ∀ i, ConvexMeasureNs2184 (M i) (M' i)) {D : ConvexMeasureNs2184 N N'}
    (hD : ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι (S i)) {x : ∀ i, (M i).F}
    (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : D.convexMeasureDef_370 (U.convexMeasureDef_2 x) = U'.convexMeasureDef_2 fun i => (d i).convexMeasureDef_370 (x i) :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_328 (U'.tensorLiouvilleDef_124 Unit) (fun i => (d i).matrixLinearDef_1292 Unit) _ _ _ _ _ (hD Unit) hx
theorem tensor_liouville_eq_lem_812 {G : Type} [Group G] {b : ConvexMeasureNs1594 G N} {g : G} {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170}
    (h : ∀ i, ConvexMeasureNs748 (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : b.convexMeasureDef_370 g (U.convexMeasureDef_2 x) = U.convexMeasureDef_2 fun i => matrix_linear_prop_lem_2170 (φ i) (h i Unit) (x i) :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_328 (U.tensorLiouvilleDef_124 Unit) _ (fun i => h i Unit) (fun i => (φ i).matrix_linear_eq_lem_13016) _ (b.matrixLinearDef_900 g Unit)
    (b.hom g).matrix_linear_eq_lem_13016 hb hx
end ConvexMeasureNs826.TensorLiouvilleNs12

end PlacedTensorLiouville
