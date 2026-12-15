module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart57
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.core_arithmetic_le_lem_2282 (f : M.matrixLinearDef_1282) {A B : M.Sub ι} (h : A ≤ B) : A.matrixLinearDef_58 f ≤ B.matrixLinearDef_58 f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.CoreArithmeticNs50 (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_794 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f (x i)) = fun k => f (arithmeticAction M.W t x k) := by
  funext k
  simp [matrix_sum_iff_lem_12, map_sum, map_smul]

theorem ConvexMeasureNs104.schemes_curves_eq_lem_248 {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.CoreArithmeticNs50 f)
    {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : S.CoreArithmeticNs50 f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.CoreArithmeticNs50, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, matrix_linear_eq_of_matrix_lem_794 f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [matrix_linear_eq_of_matrix_lem_794] using hB _ hx

theorem Sub.matrix_linear_iff_lem_584 {e : M.matrixLinearDef_1282} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.matrixLinearDef_58 e ⊤) ⊔ (S ⊓ Sub.matrixLinearDef_58 (1 - e) ⊤) ↔ S.CoreArithmeticNs50 e.1 := by
  rw [← matrix_linear_iff_lem_518 he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end CoreArithmeticNs170

namespace ConvexMeasureNs826
open CoreArithmeticNs3666 CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem matrix_linear_eq_of_inj_lem_12 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    matrixLinearDef_900 (S.matrixLinearDef_58 f : M.Sub Unit) = matrixLinearDef_900 S := by
  have hk : CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_148, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [convex_measure_eq_lem_1664 f S, hk, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

private theorem matrix_linear_iff_lem_692 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs748 φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.matrixLinearDef_58 f) (y : M.F) :
    matrix_linear_prop_lem_2170 φ (hφ Unit) y = y ↔ ∀ a, (y.step a).CoreArithmeticNs50 f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, convex_measure_eq_lem_6416, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => ?_
    rw [convex_measure_eq_lem_6416, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (tendsto_mono_exists_lem_2 hlt).ne (happ _ ▸ hφ Unit _)

private theorem bij_prop_lem_40 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Bijective f.1) :
    M.toCoreArithmeticNs170.MatrixLinearNs2004 (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((CoreArithmeticNs170.matrix_linear_prop_lem_2 f).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.swap)).1, ((CoreArithmeticNs170.matrix_linear_prop_lem_2 f).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.swap)).2,
    fun x => ?_⟩
  change arithmeticAction M.W (IsCoreArithmeticExistsPred526 R Sum.swap) x ∈ (CoreArithmeticNs170.matrix_linear_prop_lem_2 f).1 ↔ _
  rw [CoreArithmeticNs170.matrix_linear_iff_lem_18, matrix_linear_eq_lem_7196]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def bijDef_12 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Bijective f.1) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := f
  inv := ⟨_, bij_prop_lem_40 hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem matrix_linear_iff_of_bij_lem {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).CoreArithmeticNs50 f.1 := by
  obtain ⟨φ, hφ, happ⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 (bijDef_12 hf)
  exact ⟨matrix_linear_prop_lem_2170 φ (hφ Unit), convex_measure_eq_lem_3730 _ _, matrix_linear_iff_lem_692 hφ (happ Unit)⟩

private theorem artin_galois_prop_lem_240 {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : ConvexMeasureNs104 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact ConvexMeasureNs104.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ ConvexMeasureNs104.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using ConvexMeasureNs104.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using ConvexMeasureNs104.sup hA hB
  | map t _ hA => exact φ.core_arithmetic_eq_lem_4674 t _ ▸ ConvexMeasureNs104.map t hA
  | comap t _ hB => exact φ.matrix_fld_26 t _ ▸ ConvexMeasureNs104.comap t hB

private theorem matrix_linear_eq_lem_8434 {𝒰 : Set (M.Sub Unit)} {φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : ConvexMeasureNs104 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.core_arithmetic_eq_lem_4674 t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.matrix_fld_26 t _).trans (congrArg _ hB)

section ConvexMeasureGenNs
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem matrix_linear_exists_lem_1358 {S : M.Sub ι} (h : ConvexMeasureNs104 𝒰 ι S) : S ∈ M.ConvexMeasureGenNs 𝒰 ι := convex_measure_mem_lem_376 h

theorem matrix_linear_mem_lem_34 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.ConvexMeasureGenNs 𝒰 ι, ConvexMeasureNs2062.convexMeasureDef_34 S T < ε) : S ∈ M.ConvexMeasureGenNs 𝒰 ι :=
  ConvexMeasureGenNs.submodule_mem_lem_6 h

theorem matrix_linear_subset_lem_88 (h : 𝒰 ⊆ 𝒰') : M.ConvexMeasureGenNs 𝒰 ι ⊆ M.ConvexMeasureGenNs 𝒰' ι :=
  ConvexMeasureGenNs.mono fun _ hU => convex_measure_mem_lem_376 (ConvexMeasureNs104.gen (h hU))

variable {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ∀ S : M.Sub ι, matrixLinearDef_900 (M := N) (φ.app ι S) = matrixLinearDef_900 S)
include hφ

theorem matrix_linear_le_lem_160 (S T : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, convex_measure_eq_lem_1920, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem matrix_linear_mem_lem_574 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.ConvexMeasureGenNs 𝒰 ι) :
    φ.app ι S ∈ N.ConvexMeasureGenNs 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, artin_galois_prop_lem_240 h hB, (matrix_linear_le_lem_160 hφ S B).trans_lt hd⟩
end ConvexMeasureGenNs

theorem matrix_linear_eq_lem_9376 {𝒰 : Set (M.Sub Unit)} {φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170}
    (hφ : ∀ S : M.Sub ι, matrixLinearDef_900 (φ.app ι S) = matrixLinearDef_900 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.ConvexMeasureGenNs 𝒰 ι) : φ.app ι S = S := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := matrix_linear_eq_lem_8434 h hB ▸ matrix_linear_le_lem_160 hφ S B
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (φ.app ι S) B S, ConvexMeasureNs2062.convex_measure_le_lem_2826 B S]

private theorem matrix_linear_eq_lem_4964 {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ ConvexMeasureNs2062.convexMeasureDef_34 S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ ConvexMeasureNs2062.core_arithmetic_le_lem_3204 (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_3026 (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), ConvexMeasureNs2062.mono_le_lem_122 S T A,
    ConvexMeasureNs2062.mono_le_lem_122 S T B, ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 S T ((S ⊓ A) ⊔ (S ⊓ B)),
    ConvexMeasureNs2062.convex_measure_le_lem_2826 T ((S ⊓ A) ⊔ (S ⊓ B))]

section WittSubspacePointsNs4
variable {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
include h hm

theorem convex_measure_iff_lem_320 : ∃ E : Set M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 x x' S ↔ ∀ e ∈ E, S.CoreArithmeticNs50 e.1 := by
  refine ⟨Set.range fun p : {a // x.schemes_curves_eq_lem_2 {a} = 0} => (convex_measure_eq_lem_58 h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (convex_measure_eq_lem_58 h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [polynomial_rings_iff_lem_330 h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (convex_measure_eq_lem_58 h a ha).choose_spec
  rw [← CoreArithmeticNs170.Sub.matrix_linear_iff_lem_584 he, h1, h2]

theorem matrix_linear_prop_lem_266 {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, FilteredRingGrading.ConvexMeasureShiftNs2 x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.ConvexMeasureGenNs 𝒰 Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 x x' S := by
  rw [polynomial_rings_iff_lem_330 h hm]
  intro a ha
  refine matrix_linear_eq_lem_4964 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := convex_measure_prop_lem_70 h h𝒰 hB
  rw [convex_measure_iff_lem_214, convex_measure_iff_lem_214] at hk
  exact ⟨B, (polynomial_rings_iff_lem_330 h hm B).1 hk a ha, hd⟩
end WittSubspacePointsNs4

private theorem matrix_linear_eq_lem_11440 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {e : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def matrixLinearDef_1176 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (e : M.toCoreArithmeticNs170.matrixLinearDef_1282) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := matrix_linear_eq_lem_11440 he (by field_simp; ring)
  inv_val := matrix_linear_eq_lem_11440 he (by field_simp; ring)

private theorem matrix_linear_iff_lem_1130 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {e : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.CoreArithmeticNs50 (matrixLinearDef_1176 e he h₀).1.1 ↔ S.CoreArithmeticNs50 e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [matrixLinearDef_1176]

theorem abs_prop_lem_36 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hn : n.integrable_integral_eq_of_tendsto_lem = 0) (hm : FilteredRingGrading.ConvexMeasureShiftNs m m')
    (km : FilteredRingGrading.WittSubspacePointsNs4 n n' m) (h_step_hyp_56108 : FilteredRingGrading.WittSubspacePointsNs4 n n' m')
    (matrix_linear_eventually_of_submodule_lem_4 : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : FilteredRingGrading.WittSubspacePointsNs4 n n' (CoreArithmeticNs176.proj {z | ConvexMeasureNs1122 m m' z} y) := by
  obtain ⟨E, hE, h_exp_eq_hyp_8⟩ := convex_measure_iff_lem_320 h hn
  have hK := abs_eq_zero_lem_22 hm
  refine fun a => (h_exp_eq_hyp_8 _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 (matrixLinearDef_1176 e (hE e he) h₀)
  have fix : ∀ z : M.F, FilteredRingGrading.WittSubspacePointsNs4 n n' z → matrix_linear_prop_lem_2170 φ (hφ Unit) z = z := fun z hz =>
    (matrix_linear_iff_lem_692 hφ (happ Unit) z).2 fun b =>
      (matrix_linear_iff_lem_1130 (hE e he) h₀ h₁ _).2 ((h_exp_eq_hyp_8 _).1 (hz b) e he)
  have CoreArithmeticStruct312 : matrix_linear_prop_lem_2170 φ (hφ Unit) (CoreArithmeticNs176.proj {z | ConvexMeasureNs1122 m m' z} y) ∈ {z | ConvexMeasureNs1122 m m' z} := by
    show tensorLiouvilleDef_126 _ m + tensorLiouvilleDef_126 _ m' = 0
    rw [← fix m km, ← fix m' h_step_hyp_56108, convex_measure_eq_lem_7356, convex_measure_eq_lem_7356, fix m km, fix m' h_step_hyp_56108]
    exact CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 hK y
  have d := fix y matrix_linear_eventually_of_submodule_lem_4 ▸ (convex_measure_eq_lem_3730 φ (hφ Unit)).dist_eq y (CoreArithmeticNs176.proj {z | ConvexMeasureNs1122 m m' z} y)
  exact (matrix_linear_iff_lem_1130 (hE e he) h₀ h₁ _).1 <|
    ((matrix_linear_iff_lem_692 hφ (happ Unit)) _).1 (CoreArithmeticNs176.convex_measure_eq_lem_334 hK CoreArithmeticStruct312 d.le) a
end ConvexMeasureNs826

end PlacedTensorLiouville
