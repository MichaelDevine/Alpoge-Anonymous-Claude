module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart40
import Proofs.MatrixLinear.PlacedTensorLiouvilleTaggedCoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
def ConvexMeasureGenNs (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B ∧ ConvexMeasureNs2062.convexMeasureDef_34 A B < ε}
theorem abs_exists_lem_392 (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleStruct54 R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.ConvexMeasureGenNs 𝒰 ι} :=
  (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒰)).matrix_linear_eq_lem_9056
def IsAbsExistsPred260 (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) : CoreArithmeticNs170.{u} R :=
  CoreArithmeticNs170.convexMeasureDef_16 M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.ConvexMeasureGenNs 𝒰 ι}) (abs_exists_lem_392 M 𝒰)
theorem convex_measure_eq_lem_3370 (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) :
    ConvexMeasureStruct74 (IsAbsExistsPred260 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  core_arithmetic_eq_lem_15994 (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒰))
theorem convex_measure_eq_lem_7488 (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) : ConvexMeasureStruct120
    (CoreArithmeticNs3730.convexMeasureDef_16 (IsAbsExistsPred260 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (convex_measure_eq_lem_3370 M 𝒰)) :=
  core_arithmetic_eq_lem_3664 (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒰)) fun _ _ => (ConvexMeasureNs2062.convex_measure_eq_lem_5974 _).le
def gen (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) : ConvexMeasureNs826.{u} R := ConvexMeasureNs826.convexMeasureDef_16
  (CoreArithmeticNs3730.convexMeasureDef_16 (IsAbsExistsPred260 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (convex_measure_eq_lem_3370 M 𝒰))
  (convex_measure_eq_lem_7488 M 𝒰)
def convexMeasureDef_748 (M : ConvexMeasureNs826.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170 where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  core_arithmetic_eq_lem_4674 _ _ := rfl
  matrix_fld_26 _ _ := rfl
section Gen
variable {M : ConvexMeasureNs826.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem convex_measure_mem_lem_338 : ConvexMeasureNs748 (M.convexMeasureDef_748 𝒰) := fun _ _ _ => rfl
theorem convex_measure_mem_lem_376 {A : M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι A) : A ∈ M.ConvexMeasureGenNs 𝒰 ι := ConvexMeasureNs2062.convex_measure_subset_lem_38 _ h
theorem convex_measure_exists_lem_136 : Set.range ((M.convexMeasureDef_748 𝒰).app ι) = M.ConvexMeasureGenNs 𝒰 ι :=
  (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒰)).core_arithmetic_mem_lem_28
private theorem convex_measure_exists_lem_238 : ∀ U ∈ 𝒰, ∃ V ∈ (M.convexMeasureDef_748 𝒰).app Unit ⁻¹' 𝒰, (M.convexMeasureDef_748 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := convex_measure_exists_lem_136.ge (convex_measure_mem_lem_376 (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem convex_measure_eq_lem_7020 : (M.gen 𝒰).ConvexMeasureGenNs ((M.convexMeasureDef_748 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := convex_measure_exists_lem_136.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.convexMeasureDef_748 𝒰).core_arithmetic_le_of_prime_lem_10 convex_measure_exists_lem_238 hB
    exact ⟨B', hB', by rwa [convex_measure_mem_lem_338.convexMeasureDef_34] at d⟩
theorem ConvexMeasureGenNs.submodule_mem_lem_6 : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (M.ConvexMeasureGenNs 𝒰 ι) ⊆ M.ConvexMeasureGenNs 𝒰 ι := (ConvexMeasureNs2062.convex_measure_eq_lem_5974 _).le
theorem ConvexMeasureGenNs.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.ConvexMeasureGenNs 𝒱 Unit) : M.ConvexMeasureGenNs 𝒰 ι ⊆ M.ConvexMeasureGenNs 𝒱 ι := fun _ hA =>
  ConvexMeasureGenNs.submodule_mem_lem_6 fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒱)).abs_mem_lem_276 h hB, d⟩
theorem ConvexMeasureGenNs.matrix_linear_exists_lem_20 {N : ConvexMeasureNs826.{u} R} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs748 φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.ConvexMeasureGenNs 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.ConvexMeasureGenNs 𝒰 ι) : φ.app ι A ∈ N.ConvexMeasureGenNs 𝒱 ι :=
  ConvexMeasureGenNs.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.abs_sum_exists_of_deg_lem (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.convexMeasureDef_34 A B).trans_lt d⟩
theorem ConvexMeasureGenNs.convex_measure_eq_lem_3074 {N : ConvexMeasureNs826.{u} R} {φ ψ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs748 φ) (hψ : ConvexMeasureNs748 ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.ConvexMeasureGenNs 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.convexMeasureDef_34, φ.matrix_linear_eq_lem_8108 h hB, hψ.convexMeasureDef_34, ConvexMeasureNs2062.convex_measure_le_lem_2826 B] at det_eq_lem_342
  linarith
theorem abs_mem_lem_402 :
    Set.range (matrix_linear_prop_lem_2170 (M.convexMeasureDef_748 𝒰) (convex_measure_mem_lem_338 Unit)) = {y | ∀ a, y.step a ∈ M.ConvexMeasureGenNs 𝒰 Unit} := by
  rw [← convex_measure_exists_lem_136]
  exact FilteredRingGrading.abs_le_lem_1594 _ (convex_measure_mem_lem_338 Unit) (M.convexMeasureDef_748 𝒰).matrix_linear_eq_lem_13016 (M.convexMeasureDef_748 𝒰).matrix_linear_eq_lem_1646
theorem ConvexMeasureNs1594.prod_eq_zero_of_coeff_lem {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.ConvexMeasureGenNs 𝒰 Unit) :
    ∃ b : ConvexMeasureNs1594 G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.convexMeasureDef_748 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.convexMeasureDef_748 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toCoreArithmeticNs170.Hom (M.gen 𝒰).toCoreArithmeticNs170 := fun g =>
    (core_arithmetic_eq_lem_15694 (CoreArithmeticNs170.abs_iff_lem_208 𝒰)).lift ((a.hom g).comp (M.convexMeasureDef_748 𝒰)) fun _ _ A =>
      ConvexMeasureGenNs.matrix_linear_exists_lem_20 (a.convex_measure_eq_lem_6806 g) (h g) (convex_measure_exists_lem_136.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.convexMeasureDef_748 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.convexMeasureDef_748 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => convex_measure_mem_lem_338.inj_exists_lem ?_, fun g g' ι _ A => convex_measure_mem_lem_338.inj_exists_lem ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← convex_measure_mem_lem_338, hb, a.matrixLinearDef_900, convex_measure_mem_lem_338]
end Gen
theorem artin_galois_eq_lem_14 {T : Type} (M N : ConvexMeasureNs826.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))) =
      matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), matrixLinearDef_900 (M := N) (φ.app ι A) = matrixLinearDef_900 A :=
  matrix_linear_prop_lem_2252 hU hV h hgen
theorem convex_measure_eq_lem_3146 {M N : ConvexMeasureNs826.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs 𝒰 ι = Set.univ)
    {φ ψ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs748 φ) (hψ : ConvexMeasureNs748 ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := CoreArithmeticNs170.Hom.ext fun ι _ _ => ConvexMeasureGenNs.convex_measure_eq_lem_3074 hφ hψ h (by rw [hgen]; trivial)
theorem convex_measure_eq_lem_5202 {T G : Type} [Group G] [MulAction G T] (M : ConvexMeasureNs826.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) ((a i).elim ⊤ U)) =
      matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : ConvexMeasureNs1594 G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (ConvexMeasureGenNs.mono (Set.range_subset_iff.2 fun j =>
      convex_measure_mem_lem_376 (.gen ⟨some j, rfl⟩))))
  choose φ hφ polynomial_rings_prop_lem_2038 using fun g : G => artin_galois_eq_lem_14 M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _ := convex_measure_eq_lem_3146 hgen (polynomial_rings_prop_lem_2038 1) (ConvexMeasureNs748.polynomial_rings_eq_lem_6 M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    convex_measure_eq_lem_3146 hgen (polynomial_rings_prop_lem_2038 _) (ConvexMeasureNs748.comp (polynomial_rings_prop_lem_2038 g') (polynomial_rings_prop_lem_2038 g))
      (Set.forall_mem_range.2 fun j => by rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_188], fun _ _ _ _ _ => by rw [mul, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_36]⟩, polynomial_rings_prop_lem_2038⟩, app⟩
end ConvexMeasureNs826

end PlacedTensorLiouville
