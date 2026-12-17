module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Matrix.MatrixSubmoduleLinearMap53

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section complexDef_540
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def aux_sym_3327 (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem aux_iff_lem_1925 {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ aux_sym_3327 ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem eq_of_submodule_lem_53 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    aux_sym_3327 ι P ⊓ aux_sym_3327 ι Q = aux_sym_3327 ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, aux_iff_lem_1925, forall_and]

private theorem eq_of_submodule_lem_24 {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    aux_sym_3327 ι P ⊔ aux_sym_3327 ι Q = aux_sym_3327 ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (aux_iff_lem_1925.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, aux_iff_lem_1925.2 hy, fun k i => z i k, aux_iff_lem_1925.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem eq_of_matrix_submodule_lem_3 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (aux_sym_3327 ι P).map (aux_sym_47 (∀ i, V i) t) = aux_sym_3327 κ fun i => (P i).map (aux_sym_47 (V i) t) := by
  ext x
  simp only [Submodule.mem_map, aux_iff_lem_1925]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (AuxNs6161.aux_eq_lem_2388 t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (AuxNs6161.aux_eq_lem_2388 t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem comap_eq_of_matrix_submodule_lem_2 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (aux_sym_3327 κ P).comap (aux_sym_47 (∀ i, V i) t) = aux_sym_3327 ι fun i => (P i).comap (aux_sym_47 (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, aux_iff_lem_1925]
  exact forall_congr' fun i => by rw [AuxNs6161.aux_eq_lem_2388]
end complexDef_540

theorem aux_iff_lem_465 {I : Type} (M : I → AuxStruct26.{u} R) : MatrixSubmoduleComapStruct R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = aux_sym_3327 ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans aux_iff_lem_1925.symm,
      fun h x => h ▸ aux_iff_lem_1925⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [aux_iff_lem_1925, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, eq_of_submodule_lem_53 _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, eq_of_submodule_lem_24 _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, eq_of_matrix_submodule_lem_3 t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).aux_sym_254 t, comap_eq_of_matrix_submodule_lem_2 t _⟩
def aux_decl_151 {I : Type} (M : I → AuxStruct26.{u} R) : AuxStruct26.{u} R := aux_decl_157 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (aux_iff_lem_465 M)
def submoduleComapDef_2 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem comap_iff_of_submodule_lem (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ submoduleComapDef_2 A B S ↔ x ∈ AuxNs6161.aux_sym_325 (AuxNs6161.submoduleLinearMapDef_9 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ submoduleComapDef_2 A B S) (hy : y ∈ submoduleComapDef_2 A B S) : x + y ∈ submoduleComapDef_2 A B S :=
  (comap_iff_of_submodule_lem A B S).2 (add_mem ((comap_iff_of_submodule_lem A B S).1 hx) ((comap_iff_of_submodule_lem A B S).1 hy))
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem_3 (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ submoduleComapDef_2 A B S := (comap_iff_of_submodule_lem A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem_2 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ submoduleComapDef_2 A B S) : c • x ∈ submoduleComapDef_2 A B S :=
  (comap_iff_of_submodule_lem A B S).2 (Submodule.smul_mem _ c ((comap_iff_of_submodule_lem A B S).1 hx))
def submoduleComapDef_6 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := submoduleComapDef_2 A B S
  add_mem' := mem_of_submodule_comap_lem A B S
  zero_mem' := mem_of_submodule_comap_lem_3 A B S
  smul_mem' := mem_of_submodule_comap_lem_2 A B S
def Sub.aux_sym_6674 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.aux_decl_151 fun _ : ι => A).aux_sym_254 (aux_sym_10991 R Prod.swap)
theorem Sub.aux_iff_lem_1206 {A : M.Sub κ} {x} : x ∈ (A.aux_sym_6674 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.aux_sym_6674, Sub.aux_iff_lem_777, Sub.aux_sym_46, Function.comp_apply, Prod.swap_prod_mk]
section h_step_54964
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem comap_eq_of_submodule_lem_2 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B S = AuxNs6161.aux_sym_325 (AuxNs6161.submoduleLinearMapDef_9 A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => comap_iff_of_submodule_lem A B S
omit [Fintype κ] in
private theorem aux_surjective_lem_46 (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  AuxNs6161.surjective_of_linear_map_lem (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem iff_of_submodule_comap_lem {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleComapDef_6 A B S ≤ submoduleComapDef_6 A B T ↔ S ≤ T := by
  rw [comap_eq_of_submodule_lem_2, comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_lem_1127 (AuxNs6161.injective_of_submodule_lem_2 _) (aux_surjective_lem_46 A B ι)
omit [Fintype κ] in
private theorem eq_of_submodule_comap_lem_2 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S ⊓ T) = submoduleComapDef_6 A B S ⊓ submoduleComapDef_6 A B T := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_eq_lem_12681 (AuxNs6161.injective_of_submodule_lem_2 _) S T
omit [Fintype κ] in
private theorem eq_of_submodule_comap_lem (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S ⊔ T) = submoduleComapDef_6 A B S ⊔ submoduleComapDef_6 A B T := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_eq_lem_13751 (aux_surjective_lem_46 A B ι) S T
private theorem aux_eq_lem_7987 [Fintype ι] :
    submoduleComapDef_6 A B (ι := ι) ⊤ = (A.aux_sym_6674 ι).1 :=
  SetLike.ext fun _ => (Sub.aux_iff_lem_1206.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem aux_eq_lem_4285 [Fintype ι] (hBA : B ≤ A) :
    submoduleComapDef_6 A B (ι := ι) ⊥ = (B.aux_sym_6674 ι).1 :=
  SetLike.ext fun _ => (Sub.aux_iff_lem_1206.trans ⟨fun h => ⟨fun i => Sub.aux_iff_lem_16.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem matrix_of_submodule_comap_lem [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S.map (aux_sym_47 _ t)) =
      (submoduleComapDef_6 A B S).map (aux_sym_47 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        submoduleComapDef_6 A B ⊥ := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_lem_9703 (aux_surjective_lem_46 A B ι) (AuxNs6161.eq_of_matrix_linear_map_lem_20 _ t)
    (AuxNs6161.matrix_of_submodule_lem A.1 t) S
open Classical in
private theorem matrix_comap_of_submodule_lem_2 [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S.comap (aux_sym_47 _ t)) =
      (submoduleComapDef_6 A B S).comap (aux_sym_47 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        submoduleComapDef_6 A B ⊤ := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_eq_lem_4905 (AuxNs6161.injective_of_submodule_lem_2 _) (AuxNs6161.eq_of_matrix_linear_map_lem_20 _ t)
    (AuxNs6161.matrix_of_submodule_lem A.1 t) S
omit [Fintype κ] in
private theorem eq_of_submodule_lem_14 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleComapDef_6 A B S = X ⊓ submoduleComapDef_6 A B ⊤ ⊔ submoduleComapDef_6 A B ⊥ := by
  refine ⟨(X.comap (AuxNs6161.submoduleLinearMapDef_9 A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.comap_eq_of_submodule_lem X
end h_step_54964
theorem comap_mem_lem_2 (A B : M.Sub κ) (hBA : B ≤ A) : MatrixSubmoduleComapStruct R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleComapDef_6 A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      submoduleComapDef_6 A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => aux_eq_lem_4285 A B (ι := ι) hBA ▸ (B.aux_sym_6674 ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, eq_of_submodule_comap_lem_2] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, eq_of_submodule_comap_lem] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, matrix_of_submodule_comap_lem] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, matrix_comap_of_submodule_lem_2, aux_eq_lem_7987 A B] using
      M.inf_mem (M.aux_sym_6550 _ hS) (A.aux_sym_6674 _).2
def aux_sym_273 (A B : M.Sub κ) (hBA : B ≤ A) : AuxStruct26.{u} R :=
  aux_decl_157 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleComapDef_6 A B S ∈ M.D (ι × κ)}) (comap_mem_lem_2 A B hBA)
def submoduleLinearMapComapDef_3 {I : Type} {M : I → AuxStruct26.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (aux_decl_151 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_step_16056
variable {I : Type} {N : I → AuxStruct26.{u} R}
omit [Fintype ι] in
theorem aux_iff_lem_864 {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (submoduleLinearMapComapDef_3 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := aux_iff_lem_1925
omit [Fintype ι] in
private theorem aux_iff_lem_740 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (submoduleLinearMapComapDef_3 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => aux_iff_lem_864.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def auxDef_8670 (A : (aux_decl_151 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem aux_eq_lem_7597 (A : (aux_decl_151 N).Sub ι) : submoduleLinearMapComapDef_3 (auxDef_8670 A) = A :=
  Sub.ext fun x => aux_iff_lem_864.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem aux_bijective_lem_43 : Function.Bijective (submoduleLinearMapComapDef_3 : (∀ i, (N i).Sub ι) → (aux_decl_151 N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (aux_iff_lem_740 i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, aux_eq_lem_7597 A⟩⟩
theorem aux_iff_lem_490 {S T : ∀ i, (N i).Sub ι} : submoduleLinearMapComapDef_3 S ≤ submoduleLinearMapComapDef_3 T ↔ S ≤ T :=
  ⟨fun h i => Sub.aux_iff_lem_16.2 fun x hx =>
    (aux_iff_lem_740 i x).elim fun _ hy => (hy T).1 (Sub.aux_iff_lem_16.1 h ((hy S).2 hx)),
    fun h => Sub.aux_iff_lem_16.2 fun _ hy => aux_iff_lem_864.2 fun i => Sub.aux_iff_lem_16.1 (h i) (aux_iff_lem_864.1 hy i)⟩
private def auxDef_4699 : (∀ i, (N i).Sub ι) ≃o (aux_decl_151 N).Sub ι :=
  ⟨Equiv.ofBijective submoduleLinearMapComapDef_3 aux_bijective_lem_43, aux_iff_lem_490⟩
theorem aux_eq_lem_10084 (S T : ∀ i, (N i).Sub ι) : submoduleLinearMapComapDef_3 (S ⊓ T) = submoduleLinearMapComapDef_3 S ⊓ submoduleLinearMapComapDef_3 T :=
  auxDef_4699.map_inf S T
theorem aux_eq_lem_9237 (S T : ∀ i, (N i).Sub ι) : submoduleLinearMapComapDef_3 (S ⊔ T) = submoduleLinearMapComapDef_3 S ⊔ submoduleLinearMapComapDef_3 T :=
  auxDef_4699.map_sup S T
theorem aux_eq_lem_5286 : submoduleLinearMapComapDef_3 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := auxDef_4699.map_top
theorem aux_eq_lem_5646 : submoduleLinearMapComapDef_3 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := auxDef_4699.map_bot
theorem eq_of_matrix_lem_442 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    submoduleLinearMapComapDef_3 (fun i => (S i).map t) = (submoduleLinearMapComapDef_3 S).map t :=
  Subtype.ext (eq_of_matrix_submodule_lem_3 t fun i => (S i).1).symm
theorem eq_of_matrix_lem_751 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    submoduleLinearMapComapDef_3 (fun i => (S i).aux_sym_254 t) = (submoduleLinearMapComapDef_3 S).aux_sym_254 t :=
  Subtype.ext (comap_eq_of_matrix_submodule_lem_2 t fun i => (S i).1).symm
omit [Fintype ι] in
theorem aux_eq_lem_2973 (S : ∀ i, (N i).Sub ι) : auxDef_8670 (submoduleLinearMapComapDef_3 S) = S :=
  aux_bijective_lem_43.1 (aux_eq_lem_7597 _)
def Hom.auxDef_12505 (φ : ∀ i, M.Hom (N i)) : M.Hom (aux_decl_151 N) where
  app ι _ :=
    { toFun A := submoduleLinearMapComapDef_3 fun i => (φ i).app ι A
      map_sup' A B := (congrArg submoduleLinearMapComapDef_3 (funext fun _ => map_sup _ A B)).trans (aux_eq_lem_9237 _ _)
      map_inf' A B := (congrArg submoduleLinearMapComapDef_3 (funext fun _ => map_inf _ A B)).trans (aux_eq_lem_10084 _ _)
      map_top' := (congrArg submoduleLinearMapComapDef_3 (funext fun _ => map_top _)).trans aux_eq_lem_5286
      map_bot' := (congrArg submoduleLinearMapComapDef_3 (funext fun _ => map_bot _)).trans aux_eq_lem_5646 }
  aux_sym_2216 t A := (congrArg submoduleLinearMapComapDef_3 (funext fun i => (φ i).aux_sym_2216 t A)).trans (eq_of_matrix_lem_442 t _)
  matrix_fld_24 t A := (congrArg submoduleLinearMapComapDef_3 (funext fun i => (φ i).matrix_fld_24 t A)).trans (eq_of_matrix_lem_751 t _)
theorem Hom.aux_eq_lem_13350 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.auxDef_12505 φ).app ι A = submoduleLinearMapComapDef_3 fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem aux_eq_lem_1824 {A : (aux_decl_151 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : submoduleLinearMapComapDef_3 S = A) :
    auxDef_8670 A = S := h ▸ aux_eq_lem_2973 S
private def auxDef_7044 (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((aux_decl_151 N).Sub ι) ((N i).Sub ι) where
  toFun A := auxDef_8670 A i
  map_sup' A B := congrFun (aux_eq_lem_1824 (S := auxDef_8670 A ⊔ auxDef_8670 B)
    (by rw [aux_eq_lem_9237, aux_eq_lem_7597, aux_eq_lem_7597])) i
  map_inf' A B := congrFun (aux_eq_lem_1824 (S := auxDef_8670 A ⊓ auxDef_8670 B)
    (by rw [aux_eq_lem_10084, aux_eq_lem_7597, aux_eq_lem_7597])) i
  map_top' := congrFun (aux_eq_lem_1824 (S := ⊤) aux_eq_lem_5286) i
  map_bot' := congrFun (aux_eq_lem_1824 (S := ⊥) aux_eq_lem_5646) i
theorem aux_eq_lem_1444 (i : I) :
    ∃ φ : (aux_decl_151 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (submoduleLinearMapComapDef_3 S) = S i :=
  ⟨⟨fun ι _ => auxDef_7044 i ι,
    fun t A => congrFun (aux_eq_lem_1824 (S := fun i => (auxDef_8670 A i).map t)
      (by rw [eq_of_matrix_lem_442, aux_eq_lem_7597])) i,
    fun t B => congrFun (aux_eq_lem_1824 (S := fun i => (auxDef_8670 B i).aux_sym_254 t)
      (by rw [eq_of_matrix_lem_751, aux_eq_lem_7597])) i⟩, fun _ _ S => congrFun (aux_eq_lem_2973 S) i⟩
end h_step_16056
section AuxNs4330
variable {A B : M.Sub κ} {hBA : B ≤ A}
def auxDef_1217 (S : (aux_sym_273 A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleComapDef_6 A B S.1, S.2⟩
theorem aux_iff_lem_116 {S T : (aux_sym_273 A B hBA).Sub ι} : auxDef_1217 S ≤ auxDef_1217 T ↔ S ≤ T :=
  Sub.aux_iff_lem_16.trans ((iff_of_submodule_comap_lem A B).trans Sub.aux_iff_lem_16.symm)
theorem aux_eq_lem_3938 (S T : (aux_sym_273 A B hBA).Sub ι) : auxDef_1217 (S ⊓ T) = auxDef_1217 S ⊓ auxDef_1217 T :=
  Subtype.ext (eq_of_submodule_comap_lem_2 A B S.1 T.1)
theorem aux_eq_lem_7530 (S T : (aux_sym_273 A B hBA).Sub ι) : auxDef_1217 (S ⊔ T) = auxDef_1217 S ⊔ auxDef_1217 T :=
  Subtype.ext (eq_of_submodule_comap_lem A B S.1 T.1)
theorem aux_eq_lem_6665 : auxDef_1217 (⊤ : (aux_sym_273 A B hBA).Sub ι) = A.aux_sym_6674 ι := Subtype.ext (aux_eq_lem_7987 A B)
theorem aux_eq_lem_10900 : auxDef_1217 (⊥ : (aux_sym_273 A B hBA).Sub ι) = B.aux_sym_6674 ι := Subtype.ext (aux_eq_lem_4285 A B hBA)
open Classical in
theorem matrix_lem_14 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (aux_sym_273 A B hBA).Sub ι) :
    auxDef_1217 (S.map t) =
      (auxDef_1217 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.aux_sym_6674 ι' :=
  Subtype.ext ((matrix_of_submodule_comap_lem A B t S.1).trans (congrArg (_ ⊔ ·) (aux_eq_lem_4285 A B hBA)))
open Classical in
theorem matrix_lem_146 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (aux_sym_273 A B hBA).Sub ι') :
    auxDef_1217 (S.aux_sym_254 t) =
      (auxDef_1217 S).aux_sym_254 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.aux_sym_6674 ι :=
  Subtype.ext ((matrix_comap_of_submodule_lem_2 A B t S.1).trans (congrArg (_ ⊓ ·) (aux_eq_lem_7987 A B)))
theorem aux_eq_lem_4081 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (aux_sym_273 A B hBA).Sub ι, auxDef_1217 S = X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι := by
  obtain ⟨S, hS⟩ := eq_of_submodule_lem_14 A B X.1
  rw [aux_eq_lem_7987 A B, aux_eq_lem_4285 A B hBA] at hS
  exact ⟨⟨S, show submoduleComapDef_6 A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι).2⟩,
    Subtype.ext hS⟩
def auxDef_9107 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (aux_sym_273 A B hBA).Sub ι := (aux_eq_lem_4081 hBA X).choose
theorem aux_eq_lem_13440 (X : M.Sub (ι × κ)) : auxDef_1217 (auxDef_9107 hBA X) = X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι :=
  (aux_eq_lem_4081 hBA X).choose_spec
private theorem aux_injective_lem_48 : Function.Injective (auxDef_1217 : (aux_sym_273 A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (aux_iff_lem_116.1 h.le) (aux_iff_lem_116.1 h.ge)
theorem aux_le_lem_3995 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : auxDef_9107 hBA X ≤ auxDef_9107 hBA Y :=
  aux_iff_lem_116.1 (by simpa only [aux_eq_lem_13440] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.aux_eq_lem_14129 {N : AuxStruct26.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.aux_sym_6674 ι) = (φ.app κ A).aux_sym_6674 ι := by
  simp only [Sub.aux_sym_6674, Hom.matrix_fld_24, Hom.aux_eq_lem_11568]
private theorem aux_eq_lem_6073 {N : AuxStruct26.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (aux_sym_273 A B hBA).Sub ι) :
    auxDef_1217 (auxDef_9107 h' (φ.app _ (auxDef_1217 S))) = φ.app _ (auxDef_1217 S) := by
  subst hA hB
  rw [aux_eq_lem_13440, ← Hom.aux_eq_lem_14129, ← Hom.aux_eq_lem_14129, ← aux_eq_lem_6665 (hBA := hBA),
    ← aux_eq_lem_10900 (hBA := hBA), inf_eq_left.2 (φ.mono (aux_iff_lem_116.2 le_top)),
    sup_eq_left.2 (φ.mono (aux_iff_lem_116.2 bot_le))]
private def auxDef_5367 {N : AuxStruct26.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((aux_sym_273 A B hBA).Sub ι) ((aux_sym_273 A' B' h').Sub ι) where
  toFun S := auxDef_9107 h' (φ.app _ (auxDef_1217 S))
  map_sup' S T := aux_injective_lem_48 (by simp only [↓aux_eq_lem_6073 φ hA hB h', aux_eq_lem_7530,
    Hom.aux_sym_1511])
  map_inf' S T := aux_injective_lem_48 (by simp only [↓aux_eq_lem_6073 φ hA hB h', aux_eq_lem_3938,
    Hom.aux_eq_lem_2067])
  map_top' := aux_injective_lem_48 (by simp only [↓aux_eq_lem_6073 φ hA hB h', aux_eq_lem_6665,
    Hom.aux_eq_lem_14129, hA])
  map_bot' := aux_injective_lem_48 (by simp only [↓aux_eq_lem_6073 φ hA hB h', aux_eq_lem_10900,
    Hom.aux_eq_lem_14129, hB])
private theorem aux_eq_lem_8848 {N : AuxStruct26.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (aux_sym_273 A B hBA).Sub ι) :
    auxDef_1217 (auxDef_5367 φ hA hB h' ι S) = φ.app _ (auxDef_1217 S) := aux_eq_lem_6073 φ hA hB h' S
private def auxDef_5969 {N : AuxStruct26.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (aux_sym_273 A B hBA).Hom (aux_sym_273 A' B' h') where
  app ι _ := auxDef_5367 φ hA hB h' ι
  aux_sym_2216 t S := aux_injective_lem_48 (by
    simp only [aux_eq_lem_8848, matrix_lem_14, Hom.aux_sym_1511, Hom.aux_sym_2216, Hom.aux_eq_lem_14129, hB])
  matrix_fld_24 t S := aux_injective_lem_48 (by
    simp only [aux_eq_lem_8848, matrix_lem_146, Hom.aux_eq_lem_2067, Hom.matrix_fld_24, Hom.aux_eq_lem_14129, hA])
theorem Hom.aux_lem_396 {N : AuxStruct26.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (aux_sym_273 A B hBA).Hom (aux_sym_273 A' B' h'),
      ∀ ι [Fintype ι] S, auxDef_1217 (ψ.app ι S) = φ.app _ (auxDef_1217 S) :=
  ⟨auxDef_5969 φ hA hB h', fun _ _ S => aux_eq_lem_6073 φ hA hB h' S⟩
theorem AuxStruct247.aux_lem_396 {G : Type} [Group G] (a : AuxStruct247 G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : AuxStruct247 G (aux_sym_273 A B hBA),
      ∀ g ι [Fintype ι] S, auxDef_1217 ((b.hom g).app ι S) = (a.hom g).app _ (auxDef_1217 S) :=
  ⟨⟨fun g => auxDef_5969 (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => aux_injective_lem_48 ((aux_eq_lem_6073 _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => aux_injective_lem_48 (by simp only [auxDef_5969, aux_eq_lem_8848, a.mul])⟩,
    fun g _ _ S => aux_eq_lem_6073 (a.hom g) (hA g) (hB g) hBA S⟩
end AuxNs4330
theorem Hom.aux_eq_lem_4409 {I : Type} {N N' : I → AuxStruct26.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (aux_decl_151 N).Hom (aux_decl_151 N'),
      ∀ ι [Fintype ι] S, Φ.app ι (submoduleLinearMapComapDef_3 S) = submoduleLinearMapComapDef_3 fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => aux_eq_lem_1444 (N := N) i
  exact ⟨Hom.auxDef_12505 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.aux_eq_lem_13350, Hom.aux_sym_88, hp]⟩
end AuxStruct26

end aux_sym_4249
