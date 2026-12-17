module

public import Proofs.Measure.MeasureMatrixSubmoduleIff
import Proofs.Matrix.MatrixSubmoduleLinearMap27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_iff_lem_465 {I : Type} (M : I → AuxStruct26.{u} R) : MatrixSubmoduleComapStruct R (∀ i, (M i).W)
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
      exact ⟨_, (hS y).1 hy i, (AuxNs6161.aux_eq_lem_2388 t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((AuxNs6161.aux_eq_lem_2388 t (fun k i => y i k) i).trans (e i)) k⟩
  aux_sym_6550 := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).aux_sym_254 t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [AuxNs6161.aux_eq_lem_2388, Sub.iff_of_matrix_lem]
def aux_decl_151 {I : Type} (M : I → AuxStruct26.{u} R) : AuxStruct26.{u} R := aux_decl_157 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (aux_iff_lem_465 M)
def submoduleComapDef_2 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ submoduleComapDef_2 A B S) (hy : y ∈ submoduleComapDef_2 A B S) : x + y ∈ submoduleComapDef_2 A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem_3 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ submoduleComapDef_2 A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem mem_of_submodule_comap_lem_2 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ submoduleComapDef_2 A B S) : c • x ∈ submoduleComapDef_2 A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def submoduleComapDef_6 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := submoduleComapDef_2 A B S
  add_mem' := mem_of_submodule_comap_lem A B S
  zero_mem' := mem_of_submodule_comap_lem_3 A B S
  smul_mem' := mem_of_submodule_comap_lem_2 A B S
section h_step_54964
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem comap_eq_of_submodule_lem_2 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B S = AuxNs6161.aux_sym_325 (AuxNs6161.submoduleLinearMapDef_9 A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem aux_surjective_lem_46 (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  AuxNs6161.surjective_of_linear_map_lem (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem iff_of_submodule_comap_lem {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleComapDef_6 A B S ≤ submoduleComapDef_6 A B T ↔ S ≤ T := by
  rw [comap_eq_of_submodule_lem_2, comap_eq_of_submodule_lem_2, AuxNs6161.aux_lem_1127 (AuxNs6161.injective_of_submodule_lem_2 _) (aux_surjective_lem_46 A B ι)]
omit [Fintype κ] in
private theorem eq_of_submodule_comap_lem_2 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S ⊓ T) = submoduleComapDef_6 A B S ⊓ submoduleComapDef_6 A B T := by
  rw [comap_eq_of_submodule_lem_2, comap_eq_of_submodule_lem_2, comap_eq_of_submodule_lem_2, AuxNs6161.aux_eq_lem_12681 (AuxNs6161.injective_of_submodule_lem_2 _)]
omit [Fintype κ] in
private theorem eq_of_submodule_comap_lem (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S ⊔ T) = submoduleComapDef_6 A B S ⊔ submoduleComapDef_6 A B T := by
  simp only [comap_eq_of_submodule_lem_2, AuxNs6161.aux_eq_lem_13751 (aux_surjective_lem_46 A B ι)]
omit [Fintype κ] in
private theorem aux_iff_lem_1974 {x : ι × κ → M.W} : x ∈ submoduleComapDef_6 A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem aux_iff_lem_656 (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ submoduleComapDef_6 A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem aux_iff_lem_1206 [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.aux_decl_151 fun _ : ι => A).aux_sym_254 (aux_sym_10991 R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.aux_iff_lem_777.trans Sub.aux_sym_46
private theorem aux_eq_lem_7987 [Fintype ι] :
    submoduleComapDef_6 A B (ι := ι) ⊤ = ((Sub.aux_decl_151 fun _ : ι => A).aux_sym_254 (aux_sym_10991 R Prod.swap)).1 :=
  Submodule.ext fun _ => (aux_iff_lem_1974 A B).trans (aux_iff_lem_1206 A).symm
private theorem aux_eq_lem_4285 [Fintype ι] (hBA : B ≤ A) :
    submoduleComapDef_6 A B (ι := ι) ⊥ = ((Sub.aux_decl_151 fun _ : ι => B).aux_sym_254 (aux_sym_10991 R Prod.swap)).1 :=
  Submodule.ext fun _ => (aux_iff_lem_656 A B hBA).trans (aux_iff_lem_1206 B).symm
open Classical in
private theorem matrix_of_submodule_comap_lem [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S.map (aux_sym_47 _ t)) =
      (submoduleComapDef_6 A B S).map (aux_sym_47 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ submoduleComapDef_6 A B ⊥ := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_lem_9703 (aux_surjective_lem_46 A B ι) (AuxNs6161.eq_of_matrix_linear_map_lem_20 _ t) (AuxNs6161.matrix_of_submodule_lem _ t) S
open Classical in
private theorem matrix_comap_of_submodule_lem_2 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleComapDef_6 A B (S.comap (aux_sym_47 _ t)) =
      (submoduleComapDef_6 A B S).comap (aux_sym_47 M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ submoduleComapDef_6 A B ⊤ := by
  simp only [comap_eq_of_submodule_lem_2]
  exact AuxNs6161.aux_eq_lem_4905 (AuxNs6161.injective_of_submodule_lem_2 _) (AuxNs6161.eq_of_matrix_linear_map_lem_20 _ t) (AuxNs6161.matrix_of_submodule_lem _ t) S
omit [Fintype κ] in
private theorem eq_of_submodule_lem_14 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleComapDef_6 A B S = X ⊓ submoduleComapDef_6 A B ⊤ ⊔ submoduleComapDef_6 A B ⊥ := by
  simp only [comap_eq_of_submodule_lem_2]
  exact ⟨_, AuxNs6161.comap_eq_of_submodule_lem X⟩
end h_step_54964
theorem comap_mem_lem_2 (A B : M.Sub κ) (hBA : B ≤ A) : MatrixSubmoduleComapStruct R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleComapDef_6 A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], submoduleComapDef_6 A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [aux_eq_lem_7987]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], submoduleComapDef_6 A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [aux_eq_lem_4285 A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact eq_of_submodule_comap_lem_2 A B _ _ ▸ M.inf_mem hS hT
  · exact eq_of_submodule_comap_lem A B _ _ ▸ M.sup_mem hS hT
  · exact matrix_of_submodule_comap_lem A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact matrix_comap_of_submodule_lem_2 A B t _ ▸ M.inf_mem (M.aux_sym_6550 _ hS) (top _)
def aux_sym_273 (A B : M.Sub κ) (hBA : B ≤ A) : AuxStruct26.{u} R :=
  aux_decl_157 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleComapDef_6 A B S ∈ M.D (ι × κ)}) (comap_mem_lem_2 A B hBA)
def submoduleLinearMapComapDef_3 {I : Type} {M : I → AuxStruct26.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (aux_decl_151 M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section h_step_16056
variable {I : Type} {N : I → AuxStruct26.{u} R}
omit [Fintype ι] in
theorem aux_iff_lem_864 {S : ∀ i, (N i).Sub ι} {x} : x ∈ (submoduleLinearMapComapDef_3 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem aux_iff_lem_740 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (submoduleLinearMapComapDef_3 S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => aux_iff_lem_864.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem aux_bijective_lem_43 : Function.Bijective (submoduleLinearMapComapDef_3 : (∀ i, (N i).Sub ι) → (aux_decl_151 N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => aux_iff_lem_864.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := aux_iff_lem_740 i x
  rw [← hy, ← hy, e]
theorem aux_iff_lem_490 {S T : ∀ i, (N i).Sub ι} : submoduleLinearMapComapDef_3 S ≤ submoduleLinearMapComapDef_3 T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => aux_iff_lem_864.2 fun i => h i (aux_iff_lem_864.1 hx i)⟩
  obtain ⟨y, hy⟩ := aux_iff_lem_740 i x
  exact (hy T).1 (h ((hy S).2 hx))
private def auxDef_4699 : (∀ i, (N i).Sub ι) ≃o (aux_decl_151 N).Sub ι := ⟨Equiv.ofBijective submoduleLinearMapComapDef_3 aux_bijective_lem_43, aux_iff_lem_490⟩
theorem aux_eq_lem_10084 (S T : ∀ i, (N i).Sub ι) : submoduleLinearMapComapDef_3 (S ⊓ T) = submoduleLinearMapComapDef_3 S ⊓ submoduleLinearMapComapDef_3 T := auxDef_4699.map_inf S T
theorem aux_eq_lem_9237 (S T : ∀ i, (N i).Sub ι) : submoduleLinearMapComapDef_3 (S ⊔ T) = submoduleLinearMapComapDef_3 S ⊔ submoduleLinearMapComapDef_3 T := auxDef_4699.map_sup S T
theorem aux_eq_lem_5286 : submoduleLinearMapComapDef_3 (⊤ : ∀ i, (N i).Sub ι) = ⊤ := auxDef_4699.map_top
theorem aux_eq_lem_5646 : submoduleLinearMapComapDef_3 (⊥ : ∀ i, (N i).Sub ι) = ⊥ := auxDef_4699.map_bot
theorem eq_of_matrix_lem_442 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : submoduleLinearMapComapDef_3 (fun i => (S i).map t) = (submoduleLinearMapComapDef_3 S).map t := by
  refine Sub.ext fun x => aux_iff_lem_864.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, aux_iff_lem_864.2 hy,
      funext fun k => funext fun i => congrFun ((AuxNs6161.aux_eq_lem_2388 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, aux_iff_lem_864.1 hy i, (AuxNs6161.aux_eq_lem_2388 t y i).symm⟩
theorem eq_of_matrix_lem_751 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    submoduleLinearMapComapDef_3 (fun i => (S i).aux_sym_254 t) = (submoduleLinearMapComapDef_3 S).aux_sym_254 t :=
  Sub.ext fun x => aux_iff_lem_864.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (AuxNs6161.aux_eq_lem_2388 t x i).symm)).trans (Sub.iff_of_matrix_lem.trans aux_iff_lem_864).symm
def auxDef_8670 (A : (aux_decl_151 N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem aux_eq_lem_7597 (A : (aux_decl_151 N).Sub ι) : submoduleLinearMapComapDef_3 (auxDef_8670 A) = A :=
  Sub.ext fun x => aux_iff_lem_864.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem aux_eq_lem_2973 (S : ∀ i, (N i).Sub ι) : auxDef_8670 (submoduleLinearMapComapDef_3 S) = S := aux_bijective_lem_43.1 (aux_eq_lem_7597 _)
def Hom.auxDef_12505 (φ : ∀ i, M.Hom (N i)) : M.Hom (aux_decl_151 N) where
  app ι _ :=
    { toFun A := submoduleLinearMapComapDef_3 fun i => (φ i).app ι A
      map_sup' A B := by rw [← aux_eq_lem_9237]; congr; funext i; exact (φ i).aux_sym_1511 A B
      map_inf' A B := by rw [← aux_eq_lem_10084]; congr; funext i; exact (φ i).aux_eq_lem_2067 A B
      map_top' := by rw [← aux_eq_lem_5286]; congr; funext i; exact (φ i).aux_eq_lem_15408
      map_bot' := by rw [← aux_eq_lem_5646]; congr; funext i; exact (φ i).aux_sym_7875 }
  aux_sym_2216 t A := (congrArg submoduleLinearMapComapDef_3 (funext fun i => (φ i).aux_sym_2216 t A)).trans (eq_of_matrix_lem_442 t _)
  matrix_fld_24 t A := (congrArg submoduleLinearMapComapDef_3 (funext fun i => (φ i).matrix_fld_24 t A)).trans (eq_of_matrix_lem_751 t _)
theorem Hom.aux_eq_lem_13350 (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.auxDef_12505 φ).app ι A = submoduleLinearMapComapDef_3 fun i => (φ i).app ι A := rfl
theorem aux_eq_lem_1444 (i : I) : ∃ φ : (aux_decl_151 N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (submoduleLinearMapComapDef_3 S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => auxDef_8670 A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (aux_eq_lem_2973 S) i⟩
  · rw [← aux_eq_lem_7597 A, ← aux_eq_lem_7597 B, ← aux_eq_lem_9237]
    simp only [aux_eq_lem_2973, Pi.sup_apply]
  · rw [← aux_eq_lem_7597 A, ← aux_eq_lem_7597 B, ← aux_eq_lem_10084]
    simp only [aux_eq_lem_2973, Pi.inf_apply]
  · rw [← aux_eq_lem_5286]
    exact congrFun (aux_eq_lem_2973 _) i
  · rw [← aux_eq_lem_5646]
    exact congrFun (aux_eq_lem_2973 _) i
  · change auxDef_8670 (A.map t) i = (auxDef_8670 A i).map t
    rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_442, aux_eq_lem_2973, aux_eq_lem_2973]
  · change auxDef_8670 (A.aux_sym_254 t) i = (auxDef_8670 A i).aux_sym_254 t
    rw [← aux_eq_lem_7597 A, ← eq_of_matrix_lem_751, aux_eq_lem_2973, aux_eq_lem_2973]
end h_step_16056
section AuxNs4330
variable {A B : M.Sub κ} {hBA : B ≤ A}
def auxDef_1217 (S : (aux_sym_273 A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleComapDef_6 A B S.1, S.2⟩
def Sub.aux_sym_6674 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.aux_decl_151 fun _ : ι => A).aux_sym_254 (aux_sym_10991 R Prod.swap)
theorem Sub.aux_iff_lem_1206 {A : M.Sub κ} {x} : x ∈ (A.aux_sym_6674 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.aux_iff_lem_777.trans Sub.aux_sym_46
theorem aux_iff_lem_116 {S T : (aux_sym_273 A B hBA).Sub ι} : auxDef_1217 S ≤ auxDef_1217 T ↔ S ≤ T := iff_of_submodule_comap_lem A B
theorem aux_eq_lem_3938 (S T : (aux_sym_273 A B hBA).Sub ι) : auxDef_1217 (S ⊓ T) = auxDef_1217 S ⊓ auxDef_1217 T :=
  Subtype.ext (eq_of_submodule_comap_lem_2 A B S.1 T.1)
theorem aux_eq_lem_7530 (S T : (aux_sym_273 A B hBA).Sub ι) : auxDef_1217 (S ⊔ T) = auxDef_1217 S ⊔ auxDef_1217 T :=
  Subtype.ext (eq_of_submodule_comap_lem A B S.1 T.1)
theorem aux_eq_lem_6665 : auxDef_1217 (⊤ : (aux_sym_273 A B hBA).Sub ι) = A.aux_sym_6674 ι := Subtype.ext (aux_eq_lem_7987 A B)
theorem aux_eq_lem_10900 : auxDef_1217 (⊥ : (aux_sym_273 A B hBA).Sub ι) = B.aux_sym_6674 ι := Subtype.ext (aux_eq_lem_4285 A B hBA)
open Classical in
theorem matrix_lem_14 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (aux_sym_273 A B hBA).Sub ι) :
    auxDef_1217 (S.map t) = (auxDef_1217 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.aux_sym_6674 ι' :=
  Subtype.ext ((matrix_of_submodule_comap_lem A B t S.1).trans (congrArg _ (aux_eq_lem_4285 A B hBA)))
open Classical in
theorem matrix_lem_146 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (aux_sym_273 A B hBA).Sub ι') :
    auxDef_1217 (S.aux_sym_254 t) = (auxDef_1217 S).aux_sym_254 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.aux_sym_6674 ι :=
  Subtype.ext ((matrix_comap_of_submodule_lem_2 A B t S.1).trans (congrArg _ (aux_eq_lem_7987 A B)))
theorem aux_eq_lem_4081 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (aux_sym_273 A B hBA).Sub ι, auxDef_1217 S = X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι := by
  obtain ⟨S, hS⟩ := eq_of_submodule_lem_14 A B X.1
  rw [aux_eq_lem_7987, aux_eq_lem_4285 A B hBA] at hS
  have mem : submoduleComapDef_6 A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def auxDef_9107 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (aux_sym_273 A B hBA).Sub ι := (aux_eq_lem_4081 hBA X).choose
theorem aux_eq_lem_13440 (X : M.Sub (ι × κ)) : auxDef_1217 (auxDef_9107 hBA X) = X ⊓ A.aux_sym_6674 ι ⊔ B.aux_sym_6674 ι :=
  (aux_eq_lem_4081 hBA X).choose_spec
private theorem aux_injective_lem_48 : Function.Injective (auxDef_1217 : (aux_sym_273 A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (aux_iff_lem_116.1 e.le) (aux_iff_lem_116.1 e.ge)
private theorem aux_eq_lem_6594 {X : M.Sub (ι × κ)} (hB : B.aux_sym_6674 ι ≤ X) (hA : X ≤ A.aux_sym_6674 ι) :
    auxDef_1217 (auxDef_9107 hBA X) = X := by rw [aux_eq_lem_13440, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem aux_le_lem_266 (S : (aux_sym_273 A B hBA).Sub ι) : B.aux_sym_6674 ι ≤ auxDef_1217 S :=
  aux_eq_lem_10900.ge.trans (aux_iff_lem_116.2 bot_le)
private theorem aux_le_lem_1679 (S : (aux_sym_273 A B hBA).Sub ι) : auxDef_1217 S ≤ A.aux_sym_6674 ι :=
  (aux_iff_lem_116.2 le_top).trans aux_eq_lem_6665.le
theorem aux_le_lem_3995 {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : auxDef_9107 hBA X ≤ auxDef_9107 hBA Y :=
  aux_iff_lem_116.1 (by rw [aux_eq_lem_13440, aux_eq_lem_13440]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.aux_eq_lem_14129 {N : AuxStruct26.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.aux_sym_6674 ι) = (φ.app κ A).aux_sym_6674 ι := by rw [Sub.aux_sym_6674, φ.matrix_fld_24, φ.aux_eq_lem_11568, Sub.aux_sym_6674]
theorem Hom.aux_lem_396 {N : AuxStruct26.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (aux_sym_273 A B hBA).Hom (aux_sym_273 A' B' h'),
      ∀ ι [Fintype ι] S, auxDef_1217 (ψ.app ι S) = φ.app _ (auxDef_1217 S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (aux_sym_273 A B hBA).Sub ι), ∃ T : (aux_sym_273 _ _ h').Sub ι, auxDef_1217 T = φ.app _ (auxDef_1217 S) :=
    fun ι _ S => ⟨_, aux_eq_lem_6594 ((φ.aux_eq_lem_14129 B).ge.trans (φ.mono (aux_le_lem_266 S)))
      ((φ.mono (aux_le_lem_1679 S)).trans (φ.aux_eq_lem_14129 A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => aux_injective_lem_48 ?_⟩,
    fun S T => aux_injective_lem_48 ?_⟩, aux_injective_lem_48 ?_, aux_injective_lem_48 ?_⟩,
    fun t S => aux_injective_lem_48 ?_, fun t S => aux_injective_lem_48 ?_⟩, lift⟩
  · simp only [lift, aux_eq_lem_7530, aux_sym_1511]
  · simp only [lift, aux_eq_lem_3938, aux_eq_lem_2067]
  · simp only [lift, aux_eq_lem_6665, aux_eq_lem_14129]
  · simp only [lift, aux_eq_lem_10900, aux_eq_lem_14129]
  · refine (lift _ _).trans ?_
    rw [matrix_lem_14, matrix_lem_14, aux_sym_1511, φ.aux_sym_2216, aux_eq_lem_14129]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [matrix_lem_146, matrix_lem_146, aux_eq_lem_2067, φ.matrix_fld_24, aux_eq_lem_14129]
    exact congrArg (fun X => Sub.aux_sym_254 _ X ⊓ _) (lift _ S).symm
theorem AuxStruct247.aux_lem_396 {G : Type} [Group G] (a : AuxStruct247 G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : AuxStruct247 G (aux_sym_273 A B hBA),
      ∀ g ι [Fintype ι] S, auxDef_1217 ((b.hom g).app ι S) = (a.hom g).app _ (auxDef_1217 S) := by
  choose ψ hψ using fun g => (a.hom g).aux_lem_396 hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => aux_injective_lem_48 ?_, fun g h ι _ S => aux_injective_lem_48 ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end AuxNs4330
theorem Hom.aux_eq_lem_4409 {I : Type} {N N' : I → AuxStruct26.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (aux_decl_151 N).Hom (aux_decl_151 N'), ∀ ι [Fintype ι] S, Φ.app ι (submoduleLinearMapComapDef_3 S) = submoduleLinearMapComapDef_3 fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => aux_eq_lem_1444 (N := N) i
  exact ⟨Hom.auxDef_12505 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.aux_eq_lem_13350, Hom.aux_sym_88, hπ]⟩
end AuxStruct26

end aux_sym_4249
