module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure AuxStruct318 (R : Type) [CommRing R] extends AuxStruct26.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toAuxStruct26.Sub ι → toAuxStruct26.Sub ι → ℝ≥0∞
  aux_sym_7315 : ∀ {ι} [Fintype ι] {A B : toAuxStruct26.Sub ι}, A ≤ B → rel A B = 0
  fld_2898 : ∀ {ι} [Fintype ι] (A B : toAuxStruct26.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toAuxStruct26.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toAuxStruct26.Sub ι) (B : toAuxStruct26.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.aux_sym_254 t)

structure AuxStruct318.AuxNs416 {R : Type} [CommRing R] (M : AuxStruct318.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toAuxStruct26.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toAuxStruct26.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure AuxStruct328 (R : Type) [CommRing R] extends AuxStruct318.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toAuxStruct26.Sub ι}, rel A B = 0 → A ≤ B
  complete : toAuxStruct318.AuxNs416

structure aux_sym_3844 (R : Type) [CommRing R] extends AuxStruct328.{u} R where
  fin : rel (⊤ : toAuxStruct26.Sub Unit) ⊥ ≠ ∞

structure MatrixEnnrealNnrealStruct {R : Type} [CommRing R] (M : AuxStruct26.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  aux_sym_7315 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  fld_2898 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.aux_sym_254 t)
@[reducible] def AuxStruct318.aux_decl_157 {R : Type} [CommRing R] (M : AuxStruct26.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : MatrixEnnrealNnrealStruct M rel) :
    AuxStruct318.{u} R where
  toAuxStruct26 := M
  rel := rel
  aux_sym_7315 := h.aux_sym_7315
  fld_2898 := h.fld_2898
  rel_add := h.rel_add
  rel_map := h.rel_map
structure AuxStruct279 {R : Type} [CommRing R] (M : AuxStruct318.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toAuxStruct26.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.AuxNs416
  fin : M.rel (⊤ : M.toAuxStruct26.Sub Unit) ⊥ ≠ ∞
@[reducible] def aux_sym_3844.aux_decl_157 {R : Type} [CommRing R] (M : AuxStruct318.{u} R) (h : AuxStruct279 M) :
    aux_sym_3844.{u} R where
  toAuxStruct318 := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end aux_sym_4249
