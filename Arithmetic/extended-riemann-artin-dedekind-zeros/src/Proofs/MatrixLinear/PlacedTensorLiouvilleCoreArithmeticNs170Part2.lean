module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCalculusArithmeticActionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure CoreArithmeticNs170 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [val_fld_3578 : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction W t) ∈ D κ
  polynomial_rings_mem_lem_380 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (arithmeticAction W t) ∈ D ι
attribute [instance] CoreArithmeticNs170.val_fld_3578 CoreArithmeticNs170.mod

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] (M : CoreArithmeticNs170.{u} R)
theorem core_arithmetic_eq_of_zmod_lem (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.polynomial_rings_mem_lem_380 (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [matrix_eq_zero_lem_194, Submodule.comap_zero] at h
theorem matrix_linear_mem_lem_2626 {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    convex_measure_eq_lem_4092 A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.polynomial_rings_mem_lem_380 (IsCoreArithmeticExistsPred526 R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.polynomial_rings_mem_lem_380 (IsCoreArithmeticExistsPred526 R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [matrix_linear_eq_lem_10712] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem convex_measure_mem_lem_20 {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.core_arithmetic_eq_of_zmod_lem ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.core_arithmetic_eq_of_zmod_lem ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (arithmeticAction M.W t), M.map_mem t A.2⟩
def Sub.tensorLiouvilleDef_10 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (arithmeticAction M.W t), M.polynomial_rings_mem_lem_380 t B.2⟩
def Sub.convex_measure_eq_lem_4092 (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨PlacedTensorLiouville.convex_measure_eq_lem_4092 A.1 B.1, M.matrix_linear_mem_lem_2626 A.2 B.2⟩
theorem convex_measure_mem_lem_408 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.convex_measure_mem_lem_20 fun j => by
    have h := M.polynomial_rings_mem_lem_380 (IsCoreArithmeticExistsPred526 R fun i : ι => (i, j)) (A j).2
    rwa [matrix_linear_eq_lem_10712] at h
def Sub.coreArithmeticDef_34 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), convex_measure_mem_lem_408 A⟩
theorem witt_subspace_mem_of_witt_lem (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.convex_measure_mem_lem_20 fun i => by
    have h := M.polynomial_rings_mem_lem_380 (IsCoreArithmeticExistsPred526 R fun _ : Unit => i) U.2
    rw [matrix_linear_eq_lem_10712] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), witt_subspace_mem_of_witt_lem ι U⟩
def Sub.suppSumDef (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : CoreArithmeticNs170.{u} R) (N : CoreArithmeticNs170.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  core_arithmetic_eq_lem_4674 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  matrix_fld_26 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.tensorLiouvilleDef_10 t) = (app κ B).tensorLiouvilleDef_10 t
structure IsAbsEqPred2 (M : CoreArithmeticNs170.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.tensorLiouvilleDef_10 t) (B.tensorLiouvilleDef_10 t)
end CoreArithmeticNs170
namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R}
inductive ConvexMeasureNs104 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → ConvexMeasureNs104 𝒰 Unit U
  | bot (ι) [Fintype ι] : ConvexMeasureNs104 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : ConvexMeasureNs104 𝒰 ι A → ConvexMeasureNs104 𝒰 ι B → ConvexMeasureNs104 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : ConvexMeasureNs104 𝒰 ι A → ConvexMeasureNs104 𝒰 ι B → ConvexMeasureNs104 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : ConvexMeasureNs104 𝒰 ι A → ConvexMeasureNs104 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : ConvexMeasureNs104 𝒰 κ B → ConvexMeasureNs104 𝒰 ι (B.tensorLiouvilleDef_10 t)
end CoreArithmeticNs170
structure CoreArithmeticNs170.ConvexMeasureNs1594 {R : Type} [CommRing R] (G : Type) [Group G] (M : CoreArithmeticNs170.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure SubmoduleStruct54 (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction W t) ∈ D κ
  polynomial_rings_mem_lem_380 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (arithmeticAction W t) ∈ D ι
@[reducible] def CoreArithmeticNs170.convexMeasureDef_16 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : SubmoduleStruct54 R W D) : CoreArithmeticNs170.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  polynomial_rings_mem_lem_380 := h.polynomial_rings_mem_lem_380

end PlacedTensorLiouville
