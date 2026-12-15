module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt
import Proofs.MatrixLinear.MatrixLinearNs2622OverInjSurjStruct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem abs_iff_lem_50 {I : Type} (M : I → CoreArithmeticNs170.{u} R) : SubmoduleStruct54 R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (MatrixLinearNs2622.matrix_eq_lem_434 t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((MatrixLinearNs2622.matrix_eq_lem_434 t (fun k i => y i k) i).trans (e i)) k⟩
  polynomial_rings_mem_lem_380 := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).tensorLiouvilleDef_10 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [MatrixLinearNs2622.matrix_eq_lem_434, Sub.matrix_linear_iff_of_matrix_lem]
def coreArithmeticDef_34 {I : Type} (M : I → CoreArithmeticNs170.{u} R) : CoreArithmeticNs170.{u} R := convexMeasureDef_16 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (abs_iff_lem_50 M)
def IsSubmoduleAbsSubmoduleExistsPred4 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_22 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) (hy : y ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) : x + y ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_128 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem matrix_linear_mem_of_submodule_lem_74 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S) : c • x ∈ IsSubmoduleAbsSubmoduleExistsPred4 A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def submoduleSubmoduleDef_12 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := IsSubmoduleAbsSubmoduleExistsPred4 A B S
  add_mem' := matrix_linear_mem_of_submodule_lem_22 A B S
  zero_mem' := matrix_linear_mem_of_submodule_lem_128 A B S
  smul_mem' := matrix_linear_mem_of_submodule_lem_74 A B S
section h_step_hyp_62086
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_104 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B S = MatrixLinearNs2622.InjSurjStruct (MatrixLinearNs2622.submoduleDef_202 A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem surj_eq_lem_48 (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  MatrixLinearNs2622.surj_prop_lem_86 (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem matrix_linear_iff_of_submodule_lem_26 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleSubmoduleDef_12 A B S ≤ submoduleSubmoduleDef_12 A B T ↔ S ≤ T := by
  rw [matrix_linear_eq_of_submodule_lem_104, matrix_linear_eq_of_submodule_lem_104, MatrixLinearNs2622.inj_iff_lem_4 (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _) (surj_eq_lem_48 A B ι)]
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_92 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S ⊓ T) = submoduleSubmoduleDef_12 A B S ⊓ submoduleSubmoduleDef_12 A B T := by
  rw [matrix_linear_eq_of_submodule_lem_104, matrix_linear_eq_of_submodule_lem_104, matrix_linear_eq_of_submodule_lem_104, MatrixLinearNs2622.core_arithmetic_eq_lem_19672 (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _)]
omit [Fintype κ] in
private theorem matrix_linear_eq_of_submodule_lem_30 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S ⊔ T) = submoduleSubmoduleDef_12 A B S ⊔ submoduleSubmoduleDef_12 A B T := by
  simp only [matrix_linear_eq_of_submodule_lem_104, MatrixLinearNs2622.matrix_eq_lem_2522 (surj_eq_lem_48 A B ι)]
omit [Fintype κ] in
private theorem matrix_linear_iff_lem_1204 {x : ι × κ → M.W} : x ∈ submoduleSubmoduleDef_12 A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem matrix_linear_iff_lem_390 (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ submoduleSubmoduleDef_12 A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem core_arithmetic_iff_of_matrix_lem_14 [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.coreArithmeticDef_34 fun _ : ι => A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.matrix_linear_iff_lem_450.trans Sub.matrix_linear_iff_lem_6
private theorem matrix_linear_prop_lem_1170 [Fintype ι] :
    submoduleSubmoduleDef_12 A B (ι := ι) ⊤ = ((Sub.coreArithmeticDef_34 fun _ : ι => A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap)).1 :=
  Submodule.ext fun _ => (matrix_linear_iff_lem_1204 A B).trans (core_arithmetic_iff_of_matrix_lem_14 A).symm
private theorem matrix_linear_prop_lem_594 [Fintype ι] (hBA : B ≤ A) :
    submoduleSubmoduleDef_12 A B (ι := ι) ⊥ = ((Sub.coreArithmeticDef_34 fun _ : ι => B).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap)).1 :=
  Submodule.ext fun _ => (matrix_linear_iff_lem_390 A B hBA).trans (core_arithmetic_iff_of_matrix_lem_14 B).symm
open Classical in
private theorem matrix_eq_of_submodule_lem_8 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S.map (arithmeticAction _ t)) =
      (submoduleSubmoduleDef_12 A B S).map (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ submoduleSubmoduleDef_12 A B ⊥ := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.core_arithmetic_eq_of_matrix_lem_280 (surj_eq_lem_48 A B ι) (MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426 _ t) (MatrixLinearNs2622.matrix_eq_of_submodule_lem_6 _ t) S
open Classical in
private theorem matrix_eq_of_submodule_lem_16 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleSubmoduleDef_12 A B (S.comap (arithmeticAction _ t)) =
      (submoduleSubmoduleDef_12 A B S).comap (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ submoduleSubmoduleDef_12 A B ⊤ := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact MatrixLinearNs2622.matrix_linear_eq_of_submodule_inj_lem (MatrixLinearNs2622.inj_surj_eq_of_submodule_lem _) (MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426 _ t) (MatrixLinearNs2622.matrix_eq_of_submodule_lem_6 _ t) S
omit [Fintype κ] in
private theorem matrix_linear_exists_of_submodule_lem_8 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleSubmoduleDef_12 A B S = X ⊓ submoduleSubmoduleDef_12 A B ⊤ ⊔ submoduleSubmoduleDef_12 A B ⊥ := by
  simp only [matrix_linear_eq_of_submodule_lem_104]
  exact ⟨_, MatrixLinearNs2622.submodule_surj_eq_lem_6 X⟩
end h_step_hyp_62086
theorem abs_mem_lem_316 (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleStruct54 R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], submoduleSubmoduleDef_12 A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [matrix_linear_prop_lem_1170]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], submoduleSubmoduleDef_12 A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [matrix_linear_prop_lem_594 A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact matrix_linear_eq_of_submodule_lem_92 A B _ _ ▸ M.inf_mem hS hT
  · exact matrix_linear_eq_of_submodule_lem_30 A B _ _ ▸ M.sup_mem hS hT
  · exact matrix_eq_of_submodule_lem_8 A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact matrix_eq_of_submodule_lem_16 A B t _ ▸ M.inf_mem (M.polynomial_rings_mem_lem_380 _ hS) (top _)
def cont_measurable_norm_eq_lem (A B : M.Sub κ) (hBA : B ≤ A) : CoreArithmeticNs170.{u} R :=
  convexMeasureDef_16 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ)}) (abs_mem_lem_316 A B hBA)
def IsSubmoduleIffPred52 {I : Type} {M : I → CoreArithmeticNs170.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (coreArithmeticDef_34 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_step_hyp_18164
variable {I : Type} {N : I → CoreArithmeticNs170.{u} R}
omit [Fintype ι] in
theorem submodule_iff_lem_84 {S : ∀ i, (N i).Sub ι} {x} : x ∈ (IsSubmoduleIffPred52 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem matrix_linear_iff_lem_420 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (IsSubmoduleIffPred52 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => submodule_iff_lem_84.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem bij_eq_lem_42 : Function.Bijective (IsSubmoduleIffPred52 : (∀ i, (N i).Sub ι) → (coreArithmeticDef_34 N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => submodule_iff_lem_84.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := matrix_linear_iff_lem_420 i x
  rw [← hy, ← hy, e]
theorem matrix_linear_iff_lem_296 {S T : ∀ i, (N i).Sub ι} : IsSubmoduleIffPred52 S ≤ IsSubmoduleIffPred52 T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => submodule_iff_lem_84.2 fun i => h i (submodule_iff_lem_84.1 hx i)⟩
  obtain ⟨y, hy⟩ := matrix_linear_iff_lem_420 i x
  exact (hy T).1 (h ((hy S).2 hx))
private def IsCoreArithmeticPropPred36 : (∀ i, (N i).Sub ι) ≃o (coreArithmeticDef_34 N).Sub ι := ⟨Equiv.ofBijective IsSubmoduleIffPred52 bij_eq_lem_42, matrix_linear_iff_lem_296⟩
theorem matrix_linear_eq_lem_8580 (S T : ∀ i, (N i).Sub ι) : IsSubmoduleIffPred52 (S ⊓ T) = IsSubmoduleIffPred52 S ⊓ IsSubmoduleIffPred52 T := IsCoreArithmeticPropPred36.map_inf S T
theorem matrix_linear_eq_lem_7894 (S T : ∀ i, (N i).Sub ι) : IsSubmoduleIffPred52 (S ⊔ T) = IsSubmoduleIffPred52 S ⊔ IsSubmoduleIffPred52 T := IsCoreArithmeticPropPred36.map_sup S T
theorem matrix_linear_eq_lem_4438 : IsSubmoduleIffPred52 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := IsCoreArithmeticPropPred36.map_top
theorem matrix_eq_lem_1068 : IsSubmoduleIffPred52 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := IsCoreArithmeticPropPred36.map_bot
theorem matrix_eq_lem_1476 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : IsSubmoduleIffPred52 (fun i => (S i).map t) = (IsSubmoduleIffPred52 S).map t := by
  refine Sub.ext fun x => submodule_iff_lem_84.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, submodule_iff_lem_84.2 hy,
      funext fun k => funext fun i => congrFun ((MatrixLinearNs2622.matrix_eq_lem_434 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, submodule_iff_lem_84.1 hy i, (MatrixLinearNs2622.matrix_eq_lem_434 t y i).symm⟩
theorem matrix_linear_eq_of_matrix_lem_1148 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    IsSubmoduleIffPred52 (fun i => (S i).tensorLiouvilleDef_10 t) = (IsSubmoduleIffPred52 S).tensorLiouvilleDef_10 t :=
  Sub.ext fun x => submodule_iff_lem_84.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (MatrixLinearNs2622.matrix_eq_lem_434 t x i).symm)).trans (Sub.matrix_linear_iff_of_matrix_lem.trans submodule_iff_lem_84).symm
def matrixLinearDef_948 (A : (coreArithmeticDef_34 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem matrix_linear_eq_lem_6486 (A : (coreArithmeticDef_34 N).Sub ι) : IsSubmoduleIffPred52 (matrixLinearDef_948 A) = A :=
  Sub.ext fun x => submodule_iff_lem_84.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem matrix_linear_eq_lem_2384 (S : ∀ i, (N i).Sub ι) : matrixLinearDef_948 (IsSubmoduleIffPred52 S) = S := bij_eq_lem_42.1 (matrix_linear_eq_lem_6486 _)
def Hom.matrixLinearDef_1438 (φ : ∀ i, M.Hom (N i)) : M.Hom (coreArithmeticDef_34 N) where
  app ι _ :=
    { toFun A := IsSubmoduleIffPred52 fun i => (φ i).app ι A
      map_sup' A B := by rw [← matrix_linear_eq_lem_7894]; congr; funext i; exact (φ i).matrix_linear_eq_lem_1716 A B
      map_inf' A B := by rw [← matrix_linear_eq_lem_8580]; congr; funext i; exact (φ i).matrix_linear_eq_lem_1646 A B
      map_top' := by rw [← matrix_linear_eq_lem_4438]; congr; funext i; exact (φ i).matrix_linear_eq_lem_13016
      map_bot' := by rw [← matrix_eq_lem_1068]; congr; funext i; exact (φ i).matrix_linear_eq_lem_9968 }
  core_arithmetic_eq_lem_4674 t A := (congrArg IsSubmoduleIffPred52 (funext fun i => (φ i).core_arithmetic_eq_lem_4674 t A)).trans (matrix_eq_lem_1476 t _)
  matrix_fld_26 t A := (congrArg IsSubmoduleIffPred52 (funext fun i => (φ i).matrix_fld_26 t A)).trans (matrix_linear_eq_of_matrix_lem_1148 t _)
theorem Hom.matrix_linear_exists_lem_1224 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.matrixLinearDef_1438 φ).app ι A = IsSubmoduleIffPred52 fun i => (φ i).app ι A := rfl
theorem matrix_linear_eq_lem_1164 (i : I) : ∃ φ : (coreArithmeticDef_34 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (IsSubmoduleIffPred52 S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => matrixLinearDef_948 A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (matrix_linear_eq_lem_2384 S) i⟩
  · rw [← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_lem_6486 B, ← matrix_linear_eq_lem_7894]
    simp only [matrix_linear_eq_lem_2384, Pi.sup_apply]
  · rw [← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_lem_6486 B, ← matrix_linear_eq_lem_8580]
    simp only [matrix_linear_eq_lem_2384, Pi.inf_apply]
  · rw [← matrix_linear_eq_lem_4438]
    exact congrFun (matrix_linear_eq_lem_2384 _) i
  · rw [← matrix_eq_lem_1068]
    exact congrFun (matrix_linear_eq_lem_2384 _) i
  · change matrixLinearDef_948 (A.map t) i = (matrixLinearDef_948 A i).map t
    rw [← matrix_linear_eq_lem_6486 A, ← matrix_eq_lem_1476, matrix_linear_eq_lem_2384, matrix_linear_eq_lem_2384]
  · change matrixLinearDef_948 (A.tensorLiouvilleDef_10 t) i = (matrixLinearDef_948 A i).tensorLiouvilleDef_10 t
    rw [← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_of_matrix_lem_1148, matrix_linear_eq_lem_2384, matrix_linear_eq_lem_2384]
end h_step_hyp_18164
section MatrixLinearNs1734
variable {A B : M.Sub κ} {hBA : B ≤ A}
def matrixLinearDef_156 (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleSubmoduleDef_12 A B S.1, S.2⟩
def Sub.polynomial_rings_eq_lem_4394 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.coreArithmeticDef_34 fun _ : ι => A).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.swap)
theorem Sub.core_arithmetic_iff_of_matrix_lem_14 {A : M.Sub κ} {x} : x ∈ (A.polynomial_rings_eq_lem_4394 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.matrix_linear_iff_lem_450.trans Sub.matrix_linear_iff_lem_6
theorem matrix_linear_iff_lem_46 {S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι} : matrixLinearDef_156 S ≤ matrixLinearDef_156 T ↔ S ≤ T := matrix_linear_iff_of_submodule_lem_26 A B
theorem matrix_linear_eq_lem_3242 (S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 (S ⊓ T) = matrixLinearDef_156 S ⊓ matrixLinearDef_156 T :=
  Subtype.ext (matrix_linear_eq_of_submodule_lem_92 A B S.1 T.1)
theorem matrix_linear_eq_lem_6420 (S T : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 (S ⊔ T) = matrixLinearDef_156 S ⊔ matrixLinearDef_156 T :=
  Subtype.ext (matrix_linear_eq_of_submodule_lem_30 A B S.1 T.1)
theorem matrix_linear_eq_lem_5642 : matrixLinearDef_156 (⊤ : (cont_measurable_norm_eq_lem A B hBA).Sub ι) = A.polynomial_rings_eq_lem_4394 ι := Subtype.ext (matrix_linear_prop_lem_1170 A B)
theorem matrix_eq_lem_2008 : matrixLinearDef_156 (⊥ : (cont_measurable_norm_eq_lem A B hBA).Sub ι) = B.polynomial_rings_eq_lem_4394 ι := Subtype.ext (matrix_linear_prop_lem_594 A B hBA)
open Classical in
theorem matrix_eq_lem_324 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) :
    matrixLinearDef_156 (S.map t) = (matrixLinearDef_156 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.polynomial_rings_eq_lem_4394 ι' :=
  Subtype.ext ((matrix_eq_of_submodule_lem_8 A B t S.1).trans (congrArg _ (matrix_linear_prop_lem_594 A B hBA)))
open Classical in
theorem matrix_eq_lem_2912 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι') :
    matrixLinearDef_156 (S.tensorLiouvilleDef_10 t) = (matrixLinearDef_156 S).tensorLiouvilleDef_10 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.polynomial_rings_eq_lem_4394 ι :=
  Subtype.ext ((matrix_eq_of_submodule_lem_16 A B t S.1).trans (congrArg _ (matrix_linear_prop_lem_1170 A B)))
theorem matrix_linear_eq_lem_3398 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (cont_measurable_norm_eq_lem A B hBA).Sub ι, matrixLinearDef_156 S = X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι := by
  obtain ⟨S, hS⟩ := matrix_linear_exists_of_submodule_lem_8 A B X.1
  rw [matrix_linear_prop_lem_1170, matrix_linear_prop_lem_594 A B hBA] at hS
  have mem : submoduleSubmoduleDef_12 A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def matrixLinearDef_1050 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (cont_measurable_norm_eq_lem A B hBA).Sub ι := (matrix_linear_eq_lem_3398 hBA X).choose
theorem inj_eq_lem_464 (X : M.Sub (ι × κ)) : matrixLinearDef_156 (matrixLinearDef_1050 hBA X) = X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι :=
  (matrix_linear_eq_lem_3398 hBA X).choose_spec
private theorem inj_le_lem : Function.Injective (matrixLinearDef_156 : (cont_measurable_norm_eq_lem A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (matrix_linear_iff_lem_46.1 e.le) (matrix_linear_iff_lem_46.1 e.ge)
private theorem matrix_linear_eq_lem_5582 {X : M.Sub (ι × κ)} (hB : B.polynomial_rings_eq_lem_4394 ι ≤ X) (hA : X ≤ A.polynomial_rings_eq_lem_4394 ι) :
    matrixLinearDef_156 (matrixLinearDef_1050 hBA X) = X := by rw [inj_eq_lem_464, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem matrix_linear_le_lem_72 (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : B.polynomial_rings_eq_lem_4394 ι ≤ matrixLinearDef_156 S :=
  matrix_eq_lem_2008.ge.trans (matrix_linear_iff_lem_46.2 bot_le)
private theorem matrix_linear_le_lem_418 (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι) : matrixLinearDef_156 S ≤ A.polynomial_rings_eq_lem_4394 ι :=
  (matrix_linear_iff_lem_46.2 le_top).trans matrix_linear_eq_lem_5642.le
theorem matrix_linear_le_lem_918 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : matrixLinearDef_1050 hBA X ≤ matrixLinearDef_1050 hBA Y :=
  matrix_linear_iff_lem_46.1 (by rw [inj_eq_lem_464, inj_eq_lem_464]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.matrix_linear_eq_lem_11956 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.polynomial_rings_eq_lem_4394 ι) = (φ.app κ A).polynomial_rings_eq_lem_4394 ι := by rw [Sub.polynomial_rings_eq_lem_4394, φ.matrix_fld_26, φ.matrix_linear_eq_lem_9818, Sub.polynomial_rings_eq_lem_4394]
theorem Hom.matrix_linear_eq_lem_146 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (cont_measurable_norm_eq_lem A B hBA).Hom (cont_measurable_norm_eq_lem A' B' h'),
      ∀ ι [Fintype ι] S, matrixLinearDef_156 (ψ.app ι S) = φ.app _ (matrixLinearDef_156 S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (cont_measurable_norm_eq_lem A B hBA).Sub ι), ∃ T : (cont_measurable_norm_eq_lem _ _ h').Sub ι, matrixLinearDef_156 T = φ.app _ (matrixLinearDef_156 S) :=
    fun ι _ S => ⟨_, matrix_linear_eq_lem_5582 ((φ.matrix_linear_eq_lem_11956 B).ge.trans (φ.mono (matrix_linear_le_lem_72 S)))
      ((φ.mono (matrix_linear_le_lem_418 S)).trans (φ.matrix_linear_eq_lem_11956 A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => inj_le_lem ?_⟩,
    fun S T => inj_le_lem ?_⟩, inj_le_lem ?_, inj_le_lem ?_⟩,
    fun t S => inj_le_lem ?_, fun t S => inj_le_lem ?_⟩, lift⟩
  · simp only [lift, matrix_linear_eq_lem_6420, matrix_linear_eq_lem_1716]
  · simp only [lift, matrix_linear_eq_lem_3242, matrix_linear_eq_lem_1646]
  · simp only [lift, matrix_linear_eq_lem_5642, matrix_linear_eq_lem_11956]
  · simp only [lift, matrix_eq_lem_2008, matrix_linear_eq_lem_11956]
  · refine (lift _ _).trans ?_
    rw [matrix_eq_lem_324, matrix_eq_lem_324, matrix_linear_eq_lem_1716, φ.core_arithmetic_eq_lem_4674, matrix_linear_eq_lem_11956]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [matrix_eq_lem_2912, matrix_eq_lem_2912, matrix_linear_eq_lem_1646, φ.matrix_fld_26, matrix_linear_eq_lem_11956]
    exact congrArg (fun X => Sub.tensorLiouvilleDef_10 _ X ⊓ _) (lift _ S).symm
theorem ConvexMeasureNs1594.matrix_linear_eq_lem_146 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : ConvexMeasureNs1594 G (cont_measurable_norm_eq_lem A B hBA),
      ∀ g ι [Fintype ι] S, matrixLinearDef_156 ((b.hom g).app ι S) = (a.hom g).app _ (matrixLinearDef_156 S) := by
  choose ψ hψ using fun g => (a.hom g).matrix_linear_eq_lem_146 hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => inj_le_lem ?_, fun g h ι _ S => inj_le_lem ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end MatrixLinearNs1734
theorem Hom.matrix_linear_eq_lem_3654 {I : Type} {N N' : I → CoreArithmeticNs170.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (coreArithmeticDef_34 N).Hom (coreArithmeticDef_34 N'), ∀ ι [Fintype ι] S, Φ.app ι (IsSubmoduleIffPred52 S) = IsSubmoduleIffPred52 fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => matrix_linear_eq_lem_1164 (N := N) i
  exact ⟨Hom.matrixLinearDef_1438 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.matrix_linear_exists_lem_1224, Hom.matrix_linear_eq_lem_36, hπ]⟩
end CoreArithmeticNs170

end PlacedTensorLiouville
