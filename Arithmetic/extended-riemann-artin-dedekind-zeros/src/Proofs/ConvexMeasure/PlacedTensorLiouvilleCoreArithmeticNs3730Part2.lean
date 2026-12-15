module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure CoreArithmeticNs3730 (R : Type) [CommRing R] extends CoreArithmeticNs170.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toCoreArithmeticNs170.Sub ι → toCoreArithmeticNs170.Sub ι → ℝ≥0∞
  convex_measure_eq_zero_lem_766 : ∀ {ι} [Fintype ι] {A B : toCoreArithmeticNs170.Sub ι}, A ≤ B → rel A B = 0
  prop_fld_2318 : ∀ {ι} [Fintype ι] (A B : toCoreArithmeticNs170.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toCoreArithmeticNs170.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toCoreArithmeticNs170.Sub ι) (B : toCoreArithmeticNs170.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.tensorLiouvilleDef_10 t)

structure CoreArithmeticNs3730.CompleteVarieties {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toCoreArithmeticNs170.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toCoreArithmeticNs170.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure CoreArithmeticNs3872 (R : Type) [CommRing R] extends CoreArithmeticNs3730.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toCoreArithmeticNs170.Sub ι}, rel A B = 0 → A ≤ B
  complete : toCoreArithmeticNs3730.CompleteVarieties

structure ConvexMeasureNs826 (R : Type) [CommRing R] extends CoreArithmeticNs3872.{u} R where
  fin : rel (⊤ : toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞

structure ConvexMeasureStruct74 {R : Type} [CommRing R] (M : CoreArithmeticNs170.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  convex_measure_eq_zero_lem_766 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  prop_fld_2318 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.tensorLiouvilleDef_10 t)
@[reducible] def CoreArithmeticNs3730.convexMeasureDef_16 {R : Type} [CommRing R] (M : CoreArithmeticNs170.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : ConvexMeasureStruct74 M rel) :
    CoreArithmeticNs3730.{u} R where
  toCoreArithmeticNs170 := M
  rel := rel
  convex_measure_eq_zero_lem_766 := h.convex_measure_eq_zero_lem_766
  prop_fld_2318 := h.prop_fld_2318
  rel_add := h.rel_add
  rel_map := h.rel_map
structure ConvexMeasureStruct120 {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toCoreArithmeticNs170.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.CompleteVarieties
  fin : M.rel (⊤ : M.toCoreArithmeticNs170.Sub Unit) ⊥ ≠ ∞
@[reducible] def ConvexMeasureNs826.convexMeasureDef_16 {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) (h : ConvexMeasureStruct120 M) :
    ConvexMeasureNs826.{u} R where
  toCoreArithmeticNs3730 := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end PlacedTensorLiouville
