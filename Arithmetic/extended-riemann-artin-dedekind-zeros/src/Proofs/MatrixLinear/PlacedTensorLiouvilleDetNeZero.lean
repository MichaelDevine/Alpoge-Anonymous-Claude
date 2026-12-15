module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.MatrixLinear.MatrixLinearNs2622OverInjSurjStructPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section IsMonoLtPred
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def det_ne_zero_of_lin_indep_lem (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem matrix_linear_mem_of_matrix_lem_74 {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ det_ne_zero_of_lin_indep_lem ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem matrix_linear_eq_of_submodule_lem_130 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    det_ne_zero_of_lin_indep_lem ι P ⊓ det_ne_zero_of_lin_indep_lem ι Q = det_ne_zero_of_lin_indep_lem ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, matrix_linear_mem_of_matrix_lem_74, forall_and]

private theorem matrix_linear_eq_of_submodule_lem_48 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    det_ne_zero_of_lin_indep_lem ι P ⊔ det_ne_zero_of_lin_indep_lem ι Q = det_ne_zero_of_lin_indep_lem ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (matrix_linear_mem_of_matrix_lem_74.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, matrix_linear_mem_of_matrix_lem_74.2 hy, fun k i => z i k, matrix_linear_mem_of_matrix_lem_74.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem matrix_linear_eq_of_submodule_matrix_lem_10 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (det_ne_zero_of_lin_indep_lem ι P).map (arithmeticAction (∀ i, V i) t) = det_ne_zero_of_lin_indep_lem κ fun i => (P i).map (arithmeticAction (V i) t) := by
  ext x
  simp only [Submodule.mem_map, matrix_linear_mem_of_matrix_lem_74]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (MatrixLinearNs2622.matrix_eq_lem_434 t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (MatrixLinearNs2622.matrix_eq_lem_434 t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem matrix_linear_eq_of_submodule_matrix_lem_24 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (det_ne_zero_of_lin_indep_lem κ P).comap (arithmeticAction (∀ i, V i) t) = det_ne_zero_of_lin_indep_lem ι fun i => (P i).comap (arithmeticAction (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, matrix_linear_mem_of_matrix_lem_74]
  exact forall_congr' fun i => by rw [MatrixLinearNs2622.matrix_eq_lem_434]
end IsMonoLtPred

theorem abs_iff_lem_50 {I : Type} (M : I → CoreArithmeticNs170.{u} R) : SubmoduleStruct54 R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = det_ne_zero_of_lin_indep_lem ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans matrix_linear_mem_of_matrix_lem_74.symm,
      fun h x => h ▸ matrix_linear_mem_of_matrix_lem_74⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [matrix_linear_mem_of_matrix_lem_74, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, matrix_linear_eq_of_submodule_lem_130 _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, matrix_linear_eq_of_submodule_lem_48 _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, matrix_linear_eq_of_submodule_matrix_lem_10 t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).tensorLiouvilleDef_10 t, matrix_linear_eq_of_submodule_matrix_lem_24 t _⟩
def coreArithmeticDef_34 {I : Type} (M : I → CoreArithmeticNs170.{u} R) : CoreArithmeticNs170.{u} R := convexMeasureDef_16 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (abs_iff_lem_50 M)
def IsSubmoduleAbsSubmoduleExistsPred4 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem matrix_linear_iff_of_submodule_lem_16 (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S ↔ x ∈ MatrixLinearNs2622.InjSurjStruct (MatrixLinearNs2622.submoduleDef_202 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_22 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) (hy : y ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) : x + y ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S :=
  (matrix_linear_iff_of_submodule_lem_16 A B S).2 (add_mem ((matrix_linear_iff_of_submodule_lem_16 A B S).1 hx) ((matrix_linear_iff_of_submodule_lem_16 A B S).1 hy))
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_128 (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S := (matrix_linear_iff_of_submodule_lem_16 A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_74 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) : c • x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S :=
  (matrix_linear_iff_of_submodule_lem_16 A B S).2 (Submodule.smul_mem _ c ((matrix_linear_iff_of_submodule_lem_16 A B S).1 hx))
def submoduleSubmoduleDef_12 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := IsSubmoduleAbsSubmoduleExistsPred4 A B S
  add_mem' := matrix_linear_mem_of_submodule_lem_22 A B S
  zero_mem' := matrix_linear_mem_of_submodule_lem_128 A B S
  smul_mem' := matrix_linear_mem_of_submodule_lem_74 A B S
def Sub.polynomial_rings_eq_lem_4394 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.coreArithmeticDef_34 fun _ : ι => A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap)
theorem Sub.core_arithmetic_iff_of_matrix_lem_14 {A : M.Sub κ} {x} : x ∈ (A.polynomial_rings_eq_lem_4394 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.polynomial_rings_eq_lem_4394, Sub.matrix_linear_iff_lem_450, Sub.matrix_linear_iff_lem_6, Function.comp_apply, Prod.swap_prod_mk]
section h_step_hyp_62086
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_104 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B S = MatrixLinearNs2622.InjSurjStruct (MatrixLinearNs2622.submoduleDef_202 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => matrix_linear_iff_of_submodule_lem_16 A B S
omit [Fintype κ] in
private theorem surj_eq_lem_48 (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  MatrixLinearNs2622.surj_prop_lem_86 (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem matrix_linear_iff_of_submodule_lem_26 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleSubmoduleDef_12 A B S ≤ submoduleSubmoduleDef_12 A B T ↔ S ≤ T := by
  rw [matrix_linear_eq_of_submodule_lem_104, matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.inj_iff_lem_4 (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _) (surj_eq_lem_48 A B ι)
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_92 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S ⊓ T) = submoduleSubmoduleDef_12 A B S ⊓ submoduleSubmoduleDef_12 A B T := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.core_arithmetic_eq_lem_19672 (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _) S T
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_30 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S ⊔ T) = submoduleSubmoduleDef_12 A B S ⊔ submoduleSubmoduleDef_12 A B T := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.matrix_eq_lem_2522 (surj_eq_lem_48 A B ι) S T
private theorem matrix_linear_prop_lem_1170 [Fintype ι] :
    submoduleSubmoduleDef_12 A B (ι := ι) ⊤ = (A.polynomial_rings_eq_lem_4394 ι).1 :=
  SetLike.ext fun _ => (Sub.core_arithmetic_iff_of_matrix_lem_14.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem matrix_linear_prop_lem_594 [Fintype ι] (hBA : B ≤ A) :
    submoduleSubmoduleDef_12 A B (ι := ι) ⊥ = (B.polynomial_rings_eq_lem_4394 ι).1 :=
  SetLike.ext fun _ => (Sub.core_arithmetic_iff_of_matrix_lem_14.trans ⟨fun h => ⟨fun i => Sub.convex_measure_iff_lem.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem matrix_eq_of_submodule_lem_8 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S.map (arithmeticAction _ t)) =
      (submoduleSubmoduleDef_12 A B S).map (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        submoduleSubmoduleDef_12 A B ⊥ := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.core_arithmetic_eq_of_matrix_lem_280 (surj_eq_lem_48 A B ι) (MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426 _ t)
    (MatrixLinearNs2622.matrix_eq_of_submodule_lem_6 A.1 t) S
open Classical in
private theorem matrix_eq_of_submodule_lem_16 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S.comap (arithmeticAction _ t)) =
      (submoduleSubmoduleDef_12 A B S).comap (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        submoduleSubmoduleDef_12 A B ⊤ := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.matrix_linear_eq_of_submodule_inj_lem (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _) (MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426 _ t)
    (MatrixLinearNs2622.matrix_eq_of_submodule_lem_6 A.1 t) S
omit [Fintype κ] in
private theorem matrix_linear_exists_of_submodule_lem_8 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleSubmoduleDef_12 A B S = X ⊓ submoduleSubmoduleDef_12 A B ⊤ ⊔ submoduleSubmoduleDef_12 A B ⊥ := by
  refine ⟨(X.comap (MatrixLinearNs2622.submoduleDef_202 A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.submodule_surj_eq_lem_6 X
end h_step_hyp_62086
theorem abs_mem_lem_316 (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleStruct54 R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      submoduleSubmoduleDef_12 A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => matrix_linear_prop_lem_594 A B (ι := ι) hBA ▸ (B.polynomial_rings_eq_lem_4394 ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, matrix_linear_eq_of_submodule_lem_92] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, matrix_linear_eq_of_submodule_lem_30] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, matrix_eq_of_submodule_lem_8] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, matrix_eq_of_submodule_lem_16, matrix_linear_prop_lem_1170 A B] using
      M.inf_mem (M.polynomial_rings_mem_lem_380 _ hS) (A.polynomial_rings_eq_lem_4394 _).2
def cont_measurable_norm_eq_lem (A B : M.Sub κ) (hBA : B ≤ A) : CoreArithmeticNs170.{u} R :=
  convexMeasureDef_16 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ)}) (abs_mem_lem_316 A B hBA)
def IsSubmoduleIffPred52 {I : Type} {M : I → CoreArithmeticNs170.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (coreArithmeticDef_34 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_step_hyp_18164
variable {I : Type} {N : I → CoreArithmeticNs170.{u} R}
omit [Fintype ι] in
theorem submodule_iff_lem_84 {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (IsSubmoduleIffPred52 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := matrix_linear_mem_of_matrix_lem_74
omit [Fintype ι] in
private theorem matrix_linear_iff_lem_420 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (IsSubmoduleIffPred52 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => submodule_iff_lem_84.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def matrixLinearDef_948 (A : (coreArithmeticDef_34 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem matrix_linear_eq_lem_6486 (A : (coreArithmeticDef_34 N).Sub ι) : IsSubmoduleIffPred52 (matrixLinearDef_948 A) = A :=
  Sub.ext fun x => submodule_iff_lem_84.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem bij_eq_lem_42 : Function.Bijective (IsSubmoduleIffPred52 : (∀ i, (N i).Sub ι) → (coreArithmeticDef_34 N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (matrix_linear_iff_lem_420 i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, matrix_linear_eq_lem_6486 A⟩⟩
theorem matrix_linear_iff_lem_296 {S T : ∀ i, (N i).Sub ι} : IsSubmoduleIffPred52 S ≤ IsSubmoduleIffPred52 T ↔ S ≤ T :=
  ⟨fun h i => Sub.convex_measure_iff_lem.2 fun x hx =>
    (matrix_linear_iff_lem_420 i x).elim fun _ hy => (hy T).1 (Sub.convex_measure_iff_lem.1 h ((hy S).2 hx)),
    fun h => Sub.convex_measure_iff_lem.2 fun _ hy => submodule_iff_lem_84.2 fun i => Sub.convex_measure_iff_lem.1 (h i) (submodule_iff_lem_84.1 hy i)⟩
private def IsCoreArithmeticPropPred36 : (∀ i, (N i).Sub ι) ≃o (coreArithmeticDef_34 N).Sub ι :=
  ⟨Equiv.ofBijective IsSubmoduleIffPred52 bij_eq_lem_42, matrix_linear_iff_lem_296⟩
theorem matrix_linear_eq_lem_8580 (S T : ∀ i, (N i).Sub ι) : IsSubmoduleIffPred52 (S ⊓ T) = IsSubmoduleIffPred52 S ⊓ IsSubmoduleIffPred52 T :=
  IsCoreArithmeticPropPred36.map_inf S T
theorem matrix_linear_eq_lem_7894 (S T : ∀ i, (N i).Sub ι) : IsSubmoduleIffPred52 (S ⊔ T) = IsSubmoduleIffPred52 S ⊔ IsSubmoduleIffPred52 T :=
  IsCoreArithmeticPropPred36.map_sup S T
theorem matrix_linear_eq_lem_4438 : IsSubmoduleIffPred52 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := IsCoreArithmeticPropPred36.map_top
theorem matrix_eq_lem_1068 : IsSubmoduleIffPred52 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := IsCoreArithmeticPropPred36.map_bot
theorem matrix_eq_lem_1476 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    IsSubmoduleIffPred52 (fun i => (S i).map t) = (IsSubmoduleIffPred52 S).map t :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_10 t fun i => (S i).1).symm
theorem matrix_linear_eq_of_matrix_lem_1148 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    IsSubmoduleIffPred52 (fun i => (S i).tensorLiouvilleDef_10 t) = (IsSubmoduleIffPred52 S).tensorLiouvilleDef_10 t :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_24 t fun i => (S i).1).symm
omit [Fintype ι] in
theorem matrix_linear_eq_lem_2384 (S : ∀ i, (N i).Sub ι) : matrixLinearDef_948 (IsSubmoduleIffPred52 S) = S :=
  bij_eq_lem_42.1 (matrix_linear_eq_lem_6486 _)
def Hom.matrixLinearDef_1438 (φ : ∀ i, M.Hom (N i)) : M.Hom (coreArithmeticDef_34 N) where
  app ι _ :=
    { toFun A := IsSubmoduleIffPred52 fun i => (φ i).app ι A
      map_sup' A B := (congrArg IsSubmoduleIffPred52 (funext fun _ => map_sup _ A B)).trans (matrix_linear_eq_lem_7894 _ _)
      map_inf' A B := (congrArg IsSubmoduleIffPred52 (funext fun _ => map_inf _ A B)).trans (matrix_linear_eq_lem_8580 _ _)
      map_top' := (congrArg IsSubmoduleIffPred52 (funext fun _ => map_top _)).trans matrix_linear_eq_lem_4438
      map_bot' := (congrArg IsSubmoduleIffPred52 (funext fun _ => map_bot _)).trans matrix_eq_lem_1068 }
  core_arithmetic_eq_lem_4674 t A := (congrArg IsSubmoduleIffPred52 (funext fun i => (φ i).core_arithmetic_eq_lem_4674 t A)).trans (matrix_eq_lem_1476 t _)
  matrix_fld_26 t A := (congrArg IsSubmoduleIffPred52 (funext fun i => (φ i).matrix_fld_26 t A)).trans (matrix_linear_eq_of_matrix_lem_1148 t _)
theorem Hom.matrix_linear_exists_lem_1224 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.matrixLinearDef_1438 φ).app ι A = IsSubmoduleIffPred52 fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem matrix_linear_eq_lem_1476 {A : (coreArithmeticDef_34 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : IsSubmoduleIffPred52 S = A) :
    matrixLinearDef_948 A = S := h ▸ matrix_linear_eq_lem_2384 S
private def matrixLinearDef_778 (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((coreArithmeticDef_34 N).Sub ι) ((N i).Sub ι) where
  toFun A := matrixLinearDef_948 A i
  map_sup' A B := congrFun (matrix_linear_eq_lem_1476 (S := matrixLinearDef_948 A ⊔ matrixLinearDef_948 B)
    (by rw [matrix_linear_eq_lem_7894, matrix_linear_eq_lem_6486, matrix_linear_eq_lem_6486])) i
  map_inf' A B := congrFun (matrix_linear_eq_lem_1476 (S := matrixLinearDef_948 A ⊓ matrixLinearDef_948 B)
    (by rw [matrix_linear_eq_lem_8580, matrix_linear_eq_lem_6486, matrix_linear_eq_lem_6486])) i
  map_top' := congrFun (matrix_linear_eq_lem_1476 (S := ⊤) matrix_linear_eq_lem_4438) i
  map_bot' := congrFun (matrix_linear_eq_lem_1476 (S := ⊥) matrix_eq_lem_1068) i
theorem matrix_linear_eq_lem_1164 (i : I) :
    ∃ φ : (coreArithmeticDef_34 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (IsSubmoduleIffPred52 S) = S i :=
  ⟨⟨fun ι _ => matrixLinearDef_778 i ι,
    fun t A => congrFun (matrix_linear_eq_lem_1476 (S := fun i => (matrixLinearDef_948 A i).map t)
      (by rw [matrix_eq_lem_1476, matrix_linear_eq_lem_6486])) i,
    fun t B => congrFun (matrix_linear_eq_lem_1476 (S := fun i => (matrixLinearDef_948 B i).tensorLiouvilleDef_10 t)
      (by rw [matrix_linear_eq_of_matrix_lem_1148, matrix_linear_eq_lem_6486])) i⟩, fun _ _ S => congrFun (matrix_linear_eq_lem_2384 S) i⟩
end h_step_hyp_18164
section MatrixLinearNs1734
variable {A B : M.Sub κ} {hBA : B ≤ A}
def matrixLinearDef_156 (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleSubmoduleDef_12 A B S.1, S.2⟩
theorem matrix_linear_iff_lem_46 {S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι} : matrixLinearDef_156 S ≤ matrixLinearDef_156 T ↔ S ≤ T :=
  Sub.convex_measure_iff_lem.trans ((matrix_linear_iff_of_submodule_lem_26 A B).trans Sub.convex_measure_iff_lem.symm)
theorem matrix_linear_eq_lem_3242 (S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 (S ⊓ T) = matrixLinearDef_156 S ⊓ matrixLinearDef_156 T :=
  Subtype.ext (matrix_linear_eq_of_submodule_lem_92 A B S.1 T.1)
theorem matrix_linear_eq_lem_6420 (S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 (S ⊔ T) = matrixLinearDef_156 S ⊔ matrixLinearDef_156 T :=
  Subtype.ext (matrix_linear_eq_of_submodule_lem_30 A B S.1 T.1)
theorem matrix_linear_eq_lem_5642 : matrixLinearDef_156 (⊤ : (cont_measurable_norm_eq_lem A B hBA).Sub ι) = A.polynomial_rings_eq_lem_4394 ι := Subtype.ext (matrix_linear_prop_lem_1170 A B)
theorem matrix_eq_lem_2008 : matrixLinearDef_156 (⊥ : (cont_measurable_norm_eq_lem A B hBA).Sub ι) = B.polynomial_rings_eq_lem_4394 ι := Subtype.ext (matrix_linear_prop_lem_594 A B hBA)
open Classical in
theorem matrix_eq_lem_324 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) :
    matrixLinearDef_156 (S.map t) =
      (matrixLinearDef_156 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.polynomial_rings_eq_lem_4394 ι' :=
  Subtype.ext ((matrix_eq_of_submodule_lem_8 A B t S.1).trans (congrArg (_ ⊔ ·) (matrix_linear_prop_lem_594 A B hBA)))
open Classical in
theorem matrix_eq_lem_2912 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι') :
    matrixLinearDef_156 (S.tensorLiouvilleDef_10 t) =
      (matrixLinearDef_156 S).tensorLiouvilleDef_10 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.polynomial_rings_eq_lem_4394 ι :=
  Subtype.ext ((matrix_eq_of_submodule_lem_16 A B t S.1).trans (congrArg (_ ⊓ ·) (matrix_linear_prop_lem_1170 A B)))
theorem matrix_linear_eq_lem_3398 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (cont_measurable_norm_eq_lem A B hBA).Sub ι, matrixLinearDef_156 S = X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι := by
  obtain ⟨S, hS⟩ := matrix_linear_exists_of_submodule_lem_8 A B X.1
  rw [matrix_linear_prop_lem_1170 A B, matrix_linear_prop_lem_594 A B hBA] at hS
  exact ⟨⟨S, show submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι).2⟩,
    Subtype.ext hS⟩
def matrixLinearDef_1050 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (cont_measurable_norm_eq_lem A B hBA).Sub ι := (matrix_linear_eq_lem_3398 hBA X).choose
theorem inj_eq_lem_464 (X : M.Sub (ι × κ)) : matrixLinearDef_156 (matrixLinearDef_1050 hBA X) = X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι :=
  (matrix_linear_eq_lem_3398 hBA X).choose_spec
private theorem inj_le_lem : Function.Injective (matrixLinearDef_156 : (cont_measurable_norm_eq_lem A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (matrix_linear_iff_lem_46.1 h.le) (matrix_linear_iff_lem_46.1 h.ge)
theorem matrix_linear_le_lem_918 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : matrixLinearDef_1050 hBA X ≤ matrixLinearDef_1050 hBA Y :=
  matrix_linear_iff_lem_46.1 (by simpa only [inj_eq_lem_464] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.matrix_linear_eq_lem_11956 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.polynomial_rings_eq_lem_4394 ι) = (φ.app κ A).polynomial_rings_eq_lem_4394 ι := by
  simp only [Sub.polynomial_rings_eq_lem_4394, Hom.matrix_fld_26, Hom.matrix_linear_eq_lem_9818]
private theorem matrix_linear_eq_lem_5108 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) :
    matrixLinearDef_156 (matrixLinearDef_1050 h' (φ.app _ (matrixLinearDef_156 S))) = φ.app _ (matrixLinearDef_156 S) := by
  subst hA hB
  rw [inj_eq_lem_464, ← Hom.matrix_linear_eq_lem_11956, ← Hom.matrix_linear_eq_lem_11956, ← matrix_linear_eq_lem_5642 (hBA := hBA),
    ← matrix_eq_lem_2008 (hBA := hBA), inf_eq_left.2 (φ.mono (matrix_linear_iff_lem_46.2 le_top)),
    sup_eq_left.2 (φ.mono (matrix_linear_iff_lem_46.2 bot_le))]
private def matrixLinearDef_608 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((cont_measurable_norm_eq_lem A B hBA).Sub ι) ((cont_measurable_norm_eq_lem A' B' h').Sub ι) where
  toFun S := matrixLinearDef_1050 h' (φ.app _ (matrixLinearDef_156 S))
  map_sup' S T := inj_le_lem (by simp only [↓matrix_linear_eq_lem_5108 φ hA hB h', matrix_linear_eq_lem_6420,
    Hom.matrix_linear_eq_lem_1716])
  map_inf' S T := inj_le_lem (by simp only [↓matrix_linear_eq_lem_5108 φ hA hB h', matrix_linear_eq_lem_3242,
    Hom.matrix_linear_eq_lem_1646])
  map_top' := inj_le_lem (by simp only [↓matrix_linear_eq_lem_5108 φ hA hB h', matrix_linear_eq_lem_5642,
    Hom.matrix_linear_eq_lem_11956, hA])
  map_bot' := inj_le_lem (by simp only [↓matrix_linear_eq_lem_5108 φ hA hB h', matrix_eq_lem_2008,
    Hom.matrix_linear_eq_lem_11956, hB])
private theorem matrix_linear_eq_lem_7582 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) :
    matrixLinearDef_156 (matrixLinearDef_608 φ hA hB h' ι S) = φ.app _ (matrixLinearDef_156 S) := matrix_linear_eq_lem_5108 φ hA hB h' S
private def matrixLinearDef_668 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (cont_measurable_norm_eq_lem A B hBA).Hom (cont_measurable_norm_eq_lem A' B' h') where
  app ι _ := matrixLinearDef_608 φ hA hB h' ι
  core_arithmetic_eq_lem_4674 t S := inj_le_lem (by
    simp only [matrix_linear_eq_lem_7582, matrix_eq_lem_324, Hom.matrix_linear_eq_lem_1716, Hom.core_arithmetic_eq_lem_4674, Hom.matrix_linear_eq_lem_11956, hB])
  matrix_fld_26 t S := inj_le_lem (by
    simp only [matrix_linear_eq_lem_7582, matrix_eq_lem_2912, Hom.matrix_linear_eq_lem_1646, Hom.matrix_fld_26, Hom.matrix_linear_eq_lem_11956, hA])
theorem Hom.matrix_linear_eq_lem_146 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (cont_measurable_norm_eq_lem A B hBA).Hom (cont_measurable_norm_eq_lem A' B' h'),
      ∀ ι [Fintype ι] S, matrixLinearDef_156 (ψ.app ι S) = φ.app _ (matrixLinearDef_156 S) :=
  ⟨matrixLinearDef_668 φ hA hB h', fun _ _ S => matrix_linear_eq_lem_5108 φ hA hB h' S⟩
theorem ConvexMeasureNs1594.matrix_linear_eq_lem_146 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : ConvexMeasureNs1594 G (cont_measurable_norm_eq_lem A B hBA),
      ∀ g ι [Fintype ι] S, matrixLinearDef_156 ((b.hom g).app ι S) = (a.hom g).app _ (matrixLinearDef_156 S) :=
  ⟨⟨fun g => matrixLinearDef_668 (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => inj_le_lem ((matrix_linear_eq_lem_5108 _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => inj_le_lem (by simp only [matrixLinearDef_668, matrix_linear_eq_lem_7582, a.mul])⟩,
    fun g _ _ S => matrix_linear_eq_lem_5108 (a.hom g) (hA g) (hB g) hBA S⟩
end MatrixLinearNs1734
theorem Hom.matrix_linear_eq_lem_3654 {I : Type} {N N' : I → CoreArithmeticNs170.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (coreArithmeticDef_34 N).Hom (coreArithmeticDef_34 N'),
      ∀ ι [Fintype ι] S, Φ.app ι (IsSubmoduleIffPred52 S) = IsSubmoduleIffPred52 fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => matrix_linear_eq_lem_1164 (N := N) i
  exact ⟨Hom.matrixLinearDef_1438 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.matrix_linear_exists_lem_1224, Hom.matrix_linear_eq_lem_36, hp]⟩
end CoreArithmeticNs170

end PlacedTensorLiouville
