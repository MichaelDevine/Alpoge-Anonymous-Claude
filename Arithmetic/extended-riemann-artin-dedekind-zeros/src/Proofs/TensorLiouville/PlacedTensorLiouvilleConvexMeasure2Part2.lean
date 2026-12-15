module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart71
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs82Part2
import Proofs.TensorLiouville.TensorLiouvilleNs150TensorLiouvilleEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826.TensorLiouvilleNs12
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → ConvexMeasureNs826.{u} R}
  {N N' : ConvexMeasureNs826.{u} R}
  (U : TensorLiouvilleNs12 𝒰 M N)
open CoreArithmeticNs3666
abbrev convexMeasureDef_2 (x : ∀ i, (M i).F) : N.F := (U.tensorLiouvilleDef_124 Unit).convexMeasureDef_2 x
private def polynomial_rings_prop_of_val_lem (U' : TensorLiouvilleNs12 𝒰 M' N') (φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.IsSubmoduleIffPred fun i => (φ i).app ι ((U.surj_eq_lem_48 A).choose i)
private theorem tensor_liouville_eq_lem_854 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.polynomial_rings_prop_of_val_lem U' φ ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i) :=
  TensorLiouvilleNs150.tensor_liouville_eq_lem_712 U U' h (U.surj_eq_lem_48 _).choose_spec
private def idealSchemeDef_86 (U' : TensorLiouvilleNs12 𝒰 M' N') {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170 where
  app ι _ :=
    { toFun := U.polynomial_rings_prop_of_val_lem U' φ ι
      map_sup' := U.surj_eq_lem_48.forall₂.2 fun S T => by
        simp [← U.convex_measure_eq_lem_4752, U.tensor_liouville_eq_lem_854 U' h, ← U'.convex_measure_eq_lem_4752, Pi.sup_def]
      map_inf' := U.surj_eq_lem_48.forall₂.2 fun S T => by
        simp [← U.convex_measure_eq_lem_2728, U.tensor_liouville_eq_lem_854 U' h, ← U'.convex_measure_eq_lem_2728, Pi.inf_def]
      map_top' := by simp [← U.tensor_liouville_eq_lem_266, U.tensor_liouville_eq_lem_854 U' h, ← U'.tensor_liouville_eq_lem_266, Pi.top_def]
      map_bot' := by simp [← U.tensor_liouville_exists_lem_110, U.tensor_liouville_eq_lem_854 U' h, ← U'.tensor_liouville_exists_lem_110, Pi.bot_def] }
  core_arithmetic_eq_lem_4674 t := U.surj_eq_lem_48.forall.2 fun S => by
    simp [← U.matrix_eq_lem_580, U.tensor_liouville_eq_lem_854 U' h, ← U'.matrix_eq_lem_580, (φ _).core_arithmetic_eq_lem_4674]
  matrix_fld_26 t := U.surj_eq_lem_48.forall.2 fun S => by
    simp [← U.tensor_liouville_eq_of_matrix_lem_16, U.tensor_liouville_eq_lem_854 U' h, ← U'.tensor_liouville_eq_of_matrix_lem_16, (φ _).matrix_fld_26]
theorem artin_galois_eq_lem_14 (U' : TensorLiouvilleNs12 𝒰 M' N') (φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M' i).toCoreArithmeticNs170)
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) : ∃ Φ : N.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170, ConvexMeasureNs748 Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (φ i).app ι (S i) := by
  refine ⟨U.idealSchemeDef_86 U' h, fun ι _ => U.surj_eq_lem_48.forall.2 fun S => ?_,
    fun _ _ => U.tensor_liouville_eq_lem_854 U' h⟩
  simpa [idealSchemeDef_86, U.tensor_liouville_eq_lem_854 U' h, U.surj_eq_lem_26, U'.surj_eq_lem_26] using
    tensor_liouville_eq_lem_56 (h.mono fun i hi => hi ι (S i))
private theorem tensor_liouville_eq_lem_268 {G : Type} [Group G] (φ : G → ∀ i, (M i).toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170)
    (hk : ∀ g i, ConvexMeasureNs748 (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : ConvexMeasureNs1594 G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => (φ g i).app ι (S i) := by
  choose Φ h_step_hyp_674 hΦ using fun g => U.artin_galois_eq_lem_14 U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, matrixLinearDef_900 := h_step_hyp_674
           one := fun ι _ => U.surj_eq_lem_48.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.surj_eq_lem_48.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem convex_measure_eq_lem_5202 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, ConvexMeasureNs1594 (G i) (M i)) :
    ∃ b : ConvexMeasureNs1594 (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom (g i)).app ι (S i) :=
  U.tensor_liouville_eq_lem_268 (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).convex_measure_eq_lem_6806 (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem tensor_liouville_eq_lem_528 {G : Type} [Group G] (a : ∀ i, ConvexMeasureNs1594 G (M i)) : ∃ b : ConvexMeasureNs1594 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom g).app ι (S i) :=
  U.tensor_liouville_eq_lem_268 (G := G) (fun g i => (a i).hom g) (fun g i => (a i).convex_measure_eq_lem_6806 g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem tendsto_eq_lem_138 (U' : TensorLiouvilleNs12 𝒰 M' N') (d : ∀ i, ConvexMeasureNs2184 (M i) (M' i)) : ∃ D : ConvexMeasureNs2184 N N',
    ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.tensorLiouvilleDef_124 ι).convex_measure_eq_lem_2872 (U'.tensorLiouvilleDef_124 ι)
    (fun i => (d i).matrixLinearDef_1292 ι) 1 (.of_forall fun i => ⟨(d i).matrixLinearDef_1292 ι |>.monotone, fun A B _ => by
      simp [convex_measure_eq_lem_1920, ConvexMeasureNs2184.matrix_linear_eq_lem_8036]⟩)
  simp only [mono_eq_lem_128] at hF
  refine ⟨⟨F, fun ι _ => U.surj_eq_lem_48.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.surj_eq_lem_48.forall.2 fun S => ?_, fun t => U.surj_eq_lem_48.forall.2 fun S => ?_,
    U.surj_eq_lem_48.forall.2 fun S => U.surj_eq_lem_48.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.surj_eq_lem_26, U'.surj_eq_lem_26, ConvexMeasureNs2184.matrix_linear_eq_lem_8036]
  · simp [← U.tensor_liouville_eq_lem_266, hF, ← U'.tensor_liouville_eq_lem_266, Pi.top_def, ConvexMeasureNs2184.convex_measure_eq_lem_4392]
  · simpa [hF, ← U.matrix_eq_lem_580, ← U'.matrix_eq_lem_580] using U'.mono_eventually_lem_4 fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.tensor_liouville_eq_of_matrix_lem_16, ← U'.tensor_liouville_eq_of_matrix_lem_16] using U'.mono_eventually_lem_4 fun i => (d i).le_comap t (S i)
  · simp [← U.tensor_liouville_eq_lem_864, hF, ← U'.tensor_liouville_eq_lem_864, ConvexMeasureNs2184.matrix_linear_eq_lem_10316]
theorem tensor_liouville_eq_lem_602 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    matrixLinearDef_900 (U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A) = matrixLinearDef_900 A := by simp [U.surj_eq_lem_26, ConvexMeasureNs2184.matrix_linear_eq_lem_8036]
def core_arithmetic_le_of_poly_lem_2 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) : ConvexMeasureNs2184 M₀ N where
  matrixLinearDef_1292 ι _ := ⟨fun A => U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A,
    fun _ _ h => U.mono_eventually_lem_4 fun i => ((d i).matrixLinearDef_1292 ι).mono h⟩
  matrix_linear_eq_lem_8036 := U.tensor_liouville_eq_lem_602 d
  convex_measure_eq_lem_4392 ι _ := (congrArg U.IsSubmoduleIffPred (funext fun i => (d i).convex_measure_eq_lem_4392 ι)).trans U.tensor_liouville_eq_lem_266
  map_le t A := (U.matrix_eq_lem_580 t _).symm.trans_le (U.mono_eventually_lem_4 fun i => (d i).map_le t A)
  le_comap t B := (U.mono_eventually_lem_4 fun i => (d i).le_comap t B).trans_eq (U.tensor_liouville_eq_of_matrix_lem_16 t _)
  matrix_linear_eq_lem_10316 A B := (congrArg U.IsSubmoduleIffPred (funext fun i => (d i).matrix_linear_eq_lem_10316 A B)).trans (U.tensor_liouville_eq_lem_864 _ _)
theorem tensor_liouville_eq_lem_260 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.core_arithmetic_le_of_poly_lem_2 d).matrixLinearDef_1292 ι A = U.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι A := rfl
theorem tensor_liouville_eq_lem_962 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (x : M₀.F) :
    FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (d i).convexMeasureDef_370 x :=
  FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (Filter.Eventually.of_forall fun i => (d i).convex_measure_eq_lem_4110 x)
theorem tensor_liouville_eq_lem_750 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) (x : M₀.F) :
    (U.core_arithmetic_le_of_poly_lem_2 d).convexMeasureDef_370 x = U.convexMeasureDef_2 fun i => (d i).convexMeasureDef_370 x :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_200 _ _ _ _ _ _ (fun _ => (U.mono_eq_lem_128 _).symm) x
theorem tensor_liouville_prop_lem_54 {M₀ : ConvexMeasureNs826.{u} R} (d : ∀ i, ConvexMeasureNs2184 M₀ (M i)) {G : Type} [Group G] {a₀ : ConvexMeasureNs1594 G M₀}
    {a : ∀ i, ConvexMeasureNs1594 G (M i)} (h : ∀ i, (d i).IsConvexMeasureLePred124 a₀ (a i)) {b : ConvexMeasureNs1594 G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((a i).hom g).app ι (S i)) :
    (U.core_arithmetic_le_of_poly_lem_2 d).IsConvexMeasureLePred124 a₀ b := fun g ι _ A =>
  (congrArg U.IsSubmoduleIffPred (funext fun i => h i g ι A)).trans (hb g ι _).symm
def IsTensorLiouvilleEqPred6 {M₀ : ConvexMeasureNs826.{u} R} (φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170) : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170 :=
  U.hom.comp (CoreArithmeticNs170.Hom.matrixLinearDef_1438 φ)
theorem tensor_liouville_eq_lem_454 {M₀ : ConvexMeasureNs826.{u} R} (φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.IsTensorLiouvilleEqPred6 φ).app ι A = U.IsSubmoduleIffPred fun i => (φ i).app ι A := rfl
theorem tensor_liouville_prop_lem_48 {M₀ : ConvexMeasureNs826.{u} R} {φ : ∀ i, M₀.toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170}
    (h : ∀ᶠ i in (𝒰 : Filter I), ConvexMeasureNs748 (φ i)) : ConvexMeasureNs748 (U.IsTensorLiouvilleEqPred6 φ) := fun ι _ A => by
  rw [tensor_liouville_eq_lem_454, U.surj_eq_lem_26, tensor_liouville_eq_lem_56 (g := fun _ => matrixLinearDef_900 A) (h.mono fun i hi => hi ι A), tensor_liouville_eq_lem_642]
theorem tensor_liouville_eq_lem_834 (U' : TensorLiouvilleNs12 𝒰 M' N') (d : ∀ i, ConvexMeasureNs2184 (M i) (M' i)) {D : ConvexMeasureNs2184 N N'}
    (hD : ∀ ι [Fintype ι] S, D.matrixLinearDef_1292 ι (U.IsSubmoduleIffPred S) = U'.IsSubmoduleIffPred fun i => (d i).matrixLinearDef_1292 ι (S i)) {x : ∀ i, (M i).F}
    (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : D.convexMeasureDef_370 (U.convexMeasureDef_2 x) = U'.convexMeasureDef_2 fun i => (d i).convexMeasureDef_370 (x i) :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_328 (U'.tensorLiouvilleDef_124 Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem tensor_liouville_eq_lem_812 {G : Type} [Group G] {b : ConvexMeasureNs1594 G N} {g : G} {φ : ∀ i, (M i).toCoreArithmeticNs170.Hom (M i).toCoreArithmeticNs170}
    (h : ∀ i, ConvexMeasureNs748 (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) :
    b.convexMeasureDef_370 g (U.convexMeasureDef_2 x) = U.convexMeasureDef_2 fun i => matrix_linear_prop_lem_2170 (φ i) (h i Unit) (x i) :=
  (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_328 (U.tensorLiouvilleDef_124 Unit) _ _ _ _ (b.matrixLinearDef_900 g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end ConvexMeasureNs826.TensorLiouvilleNs12

end PlacedTensorLiouville
