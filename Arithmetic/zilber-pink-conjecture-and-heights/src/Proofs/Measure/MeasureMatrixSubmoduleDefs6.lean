module

public import Proofs.Measure.MeasureMatrixSubmodule12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure AuxStruct26 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [h_step_29180 : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (aux_sym_47 W t) ∈ D κ
  aux_sym_6550 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (aux_sym_47 W t) ∈ D ι
attribute [instance] AuxStruct26.h_step_29180 AuxStruct26.mod

namespace AuxStruct26
variable {R : Type} [CommRing R] (M : AuxStruct26.{u} R)
theorem aux_lem_533 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.aux_sym_6550 (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [matrix_eq_zero_lem_16, Submodule.comap_zero] at h
theorem aux_mem_lem_2593 {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    aux_sym_6126 A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.aux_sym_6550 (aux_sym_10991 R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.aux_sym_6550 (aux_sym_10991 R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [linear_map_eq_lem_49] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem i_inf_mem_lem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.aux_lem_533 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.aux_lem_533 ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (aux_sym_47 M.W t), M.map_mem t A.2⟩
def Sub.aux_sym_254 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (aux_sym_47 M.W t), M.aux_sym_6550 t B.2⟩
def Sub.aux_sym_6126 (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨aux_sym_4249.aux_sym_6126 A.1 B.1, M.aux_mem_lem_2593 A.2 B.2⟩
theorem aux_mem_lem_2124 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.i_inf_mem_lem fun j => by
    have h := M.aux_sym_6550 (aux_sym_10991 R fun i : ι => (i, j)) (A j).2
    rwa [linear_map_eq_lem_49] at h
def Sub.aux_decl_151 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), aux_mem_lem_2124 A⟩
theorem aux_lem_26 (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.i_inf_mem_lem fun i => by
    have h := M.aux_sym_6550 (aux_sym_10991 R fun _ : Unit => i) U.2
    rw [linear_map_eq_lem_49] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), aux_lem_26 ι U⟩
def Sub.aux_sym_139 (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : AuxStruct26.{u} R) (N : AuxStruct26.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  matrix_fld_24 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.aux_sym_254 t) = (app κ B).aux_sym_254 t
structure aux_decl_141 (M : AuxStruct26.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.aux_sym_254 t) (B.aux_sym_254 t)
end AuxStruct26
namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R}
inductive AuxNs457 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → AuxNs457 𝒰 Unit U
  | bot (ι) [Fintype ι] : AuxNs457 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : AuxNs457 𝒰 ι A → AuxNs457 𝒰 ι B → AuxNs457 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : AuxNs457 𝒰 ι A → AuxNs457 𝒰 ι B → AuxNs457 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : AuxNs457 𝒰 ι A → AuxNs457 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : AuxNs457 𝒰 κ B → AuxNs457 𝒰 ι (B.aux_sym_254 t)
end AuxStruct26
structure AuxStruct26.AuxStruct247 {R : Type} [CommRing R] (G : Type) [Group G] (M : AuxStruct26.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure MatrixSubmoduleComapStruct (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (aux_sym_47 W t) ∈ D κ
  aux_sym_6550 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (aux_sym_47 W t) ∈ D ι
@[reducible] def AuxStruct26.aux_decl_157 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : MatrixSubmoduleComapStruct R W D) : AuxStruct26.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  aux_sym_6550 := h.aux_sym_6550

end aux_sym_4249
